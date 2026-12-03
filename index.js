/*!
 * serve-static
 * Copyright(c) 2010 Sencha Inc.
 * Copyright(c) 2011 TJ Holowaychuk
 * Copyright(c) 2014-2016 Douglas Christopher Wilson
 * MIT Licensed
 */

'use strict'

/**
 * Module dependencies.
 * @private
 */

var encodeUrl = require('encodeurl')
var escapeHtml = require('escape-html')
var fs = require('fs')
var mime = require('mime-types')
var parseUrl = require('parseurl')
var resolve = require('path').resolve
var send = require('send')
var url = require('url')

/**
 * Compression encodings understood by this module, in the order used to
 * break a tie between encodings accepted with the same quality.
 * @private
 */

var ENCODINGS = ['br', 'gzip']

/**
 * File extension used for the precompressed copy of each encoding.
 * @private
 */

var ENCODING_EXTENSIONS = {
  br: '.br',
  gzip: '.gz'
}

/**
 * How long (in milliseconds) a resolved variant index is kept around.
 * @private
 */

var VARIANT_CACHE_TTL = 10000

/**
 * Module exports.
 * @public
 */

module.exports = serveStatic

/**
 * @param {string} root
 * @param {object} [options]
 * @return {function}
 * @public
 */

function serveStatic (root, options) {
  if (!root) {
    throw new TypeError('root path required')
  }

  if (typeof root !== 'string') {
    throw new TypeError('root path must be a string')
  }

  // copy options object
  var opts = Object.create(options || null)

  // fall-through
  var fallthrough = opts.fallthrough !== false

  // default redirect
  var redirect = opts.redirect !== false

  // headers listener
  var setHeaders = opts.setHeaders

  if (setHeaders && typeof setHeaders !== 'function') {
    throw new TypeError('option setHeaders must be function')
  }

  // setup options for send
  opts.maxage = opts.maxage || opts.maxAge || 0
  opts.root = resolve(root)

  // precompressed file support
  var encodings = normalizeEncodings(opts.precompressed)

  // short-lived index of resolved compressed variants, keyed by file path
  var variantCache = new Map()

  // in-flight variant probes, keyed by file path
  var variantProbes = new Map()

  // construct directory listener
  var onDirectory = redirect
    ? createRedirectDirectoryListener()
    : createNotFoundDirectoryListener()

  return function serveStatic (req, res, next) {
    if (req.method !== 'GET' && req.method !== 'HEAD') {
      if (fallthrough) {
        return next()
      }

      // method not allowed
      res.statusCode = 405
      res.setHeader('Allow', 'GET, HEAD')
      res.setHeader('Content-Length', '0')
      res.end()
      return
    }

    var forwardError = !fallthrough
    var originalUrl = parseUrl.original(req)
    var path = parseUrl(req).pathname

    // make sure redirect occurs at mount
    if (path === '/' && originalUrl.pathname.substr(-1) !== '/') {
      path = ''
    }

    // create send stream
    var stream = send(req, path, opts)

    // negotiate and redirect to a precompressed variant when enabled
    if (encodings.length !== 0) {
      attachPrecompressed(stream, {
        cache: variantCache,
        encodings: encodings,
        probes: variantProbes,
        req: req
      })
    }

    // add directory handler
    stream.on('directory', onDirectory)

    // add headers listener
    if (setHeaders) {
      stream.on('headers', setHeaders)
    }

    // announce content negotiation once user headers have been applied
    if (encodings.length !== 0) {
      stream.on('headers', function onVary (res) {
        appendVary(res, 'Accept-Encoding')
      })
    }

    // add file listener for fallthrough
    if (fallthrough) {
      stream.on('file', function onFile () {
        // once file is determined, always forward error
        forwardError = true
      })
    }

    // forward errors
    stream.on('error', function error (err) {
      if (forwardError || !(err.statusCode < 500)) {
        next(err)
        return
      }

      next()
    })

    // pipe
    stream.pipe(res)
  }
}

/**
 * Collapse all leading slashes into a single slash
 * @private
 */
function collapseLeadingSlashes (str) {
  for (var i = 0; i < str.length; i++) {
    if (str.charCodeAt(i) !== 0x2f /* / */) {
      break
    }
  }

  return i > 1
    ? '/' + str.substr(i)
    : str
}

/**
 * Normalize the `precompressed` option into a list of supported encodings.
 *
 * @param {boolean|string[]} [value]
 * @return {string[]}
 * @private
 */

function normalizeEncodings (value) {
  if (!value) {
    return []
  }

  var list = Array.isArray(value) ? value : ENCODINGS

  return list.filter(function (encoding) {
    return ENCODINGS.indexOf(encoding) !== -1
  })
}

/**
 * Select the best encoding from an `Accept-Encoding` header according to
 * quality values. Returns `null` when none of the supported encodings is
 * accepted, signalling that the original file must be sent.
 *
 * @param {string} header
 * @param {string[]} supported
 * @return {string|null}
 * @private
 */

function selectEncoding (header, supported) {
  if (typeof header !== 'string' || header.length === 0) {
    return null
  }

  var accepted = Object.create(null)

  header.split(',').forEach(function (entry) {
    var params = entry.split(';')
    var coding = params[0].trim().toLowerCase()
    var q = 1

    for (var i = 1; i < params.length; i++) {
      var param = params[i].trim()
      if (param.substr(0, 2) === 'q=') {
        q = parseFloat(param.substr(2))
      }
    }

    if (coding !== 'identity' && (accepted[coding] === undefined || q > accepted[coding])) {
      accepted[coding] = q
    }
  })

  var wildcard = accepted['*']
  var selected = null
  var selectedQ = -1

  for (var j = 0; j < supported.length; j++) {
    var encoding = supported[j]
    var quality = accepted[encoding]

    if (quality === undefined && wildcard !== undefined) {
      quality = wildcard
    }

    if (quality === undefined || quality <= 0 || quality <= selectedQ) {
      continue
    }

    selected = encoding
    selectedQ = quality
  }

  return selected
}

/**
 * Probe the filesystem for compressed variants of `path`.
 *
 * @param {string} path
 * @param {string[]} encodings
 * @param {function} callback
 * @private
 */

function statFingerprint (stat) {
  return stat.mtimeMs + ':' + stat.size + ':' + stat.ino
}

function probeVariants (path, encodings, callback) {
  fs.stat(path, function onstat (err, stat) {
    if (err || !stat.isFile()) {
      callback(null)
      return
    }

    var result = { fingerprint: statFingerprint(stat), variants: Object.create(null) }
    var pending = encodings.length

    if (pending === 0) {
      callback(result)
      return
    }

    encodings.forEach(function (encoding) {
      var variantPath = path + ENCODING_EXTENSIONS[encoding]

      fs.stat(variantPath, function (variantErr, variantStat) {
        if (!variantErr && variantStat.isFile() && variantStat.mtimeMs <= stat.mtimeMs) {
          result.variants[encoding] = {
            path: variantPath,
            stat: variantStat
          }
        }

        pending -= 1
        if (pending === 0) {
          callback(result)
        }
      })
    })
  })
}

/**
 * Resolve the compressed variants of `path`, reusing a short-lived index and
 * coalescing concurrent probes for the same path into one filesystem check.
 *
 * @param {string} path
 * @param {object} state
 * @param {function} callback
 * @private
 */

function resolveVariants (path, state, callback) {
  var cached = state.cache.get(path)

  if (cached !== undefined) {
    if (Date.now() - cached.time < VARIANT_CACHE_TTL) {
      callback(cached.entry)
      return
    }

    state.cache.delete(path)
  }

  var probe = state.probes.get(path)

  if (probe === undefined) {
    probe = []
    state.probes.set(path, probe)

    probeVariants(path, state.encodings, function onprobe (entry) {
      state.probes.delete(path)

      if (entry !== null) {
        state.cache.set(path, { entry: entry, time: Date.now() })
      }

      probe.forEach(function (waiting) {
        waiting(entry)
      })
    })
  }

  probe.push(callback)
}

/**
 * Add `value` to the `Vary` response header without duplicating entries.
 *
 * @param {object} res
 * @param {string} value
 * @private
 */

function appendVary (res, value) {
  var header = res.getHeader('Vary')

  if (header === undefined) {
    res.setHeader('Vary', value)
    return
  }

  var values = String(header).split(',').map(function (entry) {
    return entry.trim().toLowerCase()
  })

  if (values.indexOf(value.toLowerCase()) === -1) {
    res.setHeader('Vary', String(header) + ', ' + value)
  }
}

/**
 * Wire precompressed variant negotiation onto a `send` stream.
 *
 * @param {object} stream
 * @param {object} state
 * @private
 */

function attachPrecompressed (stream, state) {
  var sendFile = stream.send.bind(stream)
  var variant = null

  // restore the content type of the original file on the variant response
  stream.on('headers', function onHeaders (res) {
    if (variant !== null) {
      var type = mime.contentType(mime.lookup(variant.typePath) || 'application/octet-stream')

      if (type) {
        res.setHeader('Content-Type', type)
      }

      res.setHeader('Content-Encoding', variant.encoding)
    }
  })

  // negotiate a precompressed variant before the transfer starts
  stream.send = function send (path, stat) {
    var encoding = selectEncoding(state.req.headers['accept-encoding'], state.encodings)

    if (encoding === null) {
      sendFile(path, stat)
      return
    }

    resolveVariants(path, state, function onvariants (entry) {
      var candidate = entry && entry.variants[encoding]

      if (candidate === undefined) {
        sendFile(path, stat)
        return
      }

      // re-stat the original file so a cached index cannot outlive it
      fs.stat(path, function (err, currentStat) {
        if (err || statFingerprint(currentStat) !== entry.fingerprint) {
          sendFile(path, stat)
          return
        }

        variant = {
          encoding: encoding,
          path: candidate.path,
          stat: candidate.stat,
          typePath: path
        }

        sendFile(variant.path, variant.stat)
      })
    })
  }
}

/**
 * Create a minimal HTML document.
 *
 * @param {string} title
 * @param {string} body
 * @private
 */

function createHtmlDocument (title, body) {
  return '<!DOCTYPE html>\n' +
    '<html lang="en">\n' +
    '<head>\n' +
    '<meta charset="utf-8">\n' +
    '<title>' + title + '</title>\n' +
    '</head>\n' +
    '<body>\n' +
    '<pre>' + body + '</pre>\n' +
    '</body>\n' +
    '</html>\n'
}

/**
 * Create a directory listener that just 404s.
 * @private
 */

function createNotFoundDirectoryListener () {
  return function notFound () {
    this.error(404)
  }
}

/**
 * Create a directory listener that performs a redirect.
 * @private
 */

function createRedirectDirectoryListener () {
  return function redirect (res) {
    if (this.hasTrailingSlash()) {
      this.error(404)
      return
    }

    // get original URL
    var originalUrl = parseUrl.original(this.req)

    // append trailing slash
    originalUrl.path = null
    originalUrl.pathname = collapseLeadingSlashes(originalUrl.pathname + '/')

    // reformat the URL
    var loc = encodeUrl(url.format(originalUrl))
    var doc = createHtmlDocument('Redirecting', 'Redirecting to ' + escapeHtml(loc))

    // send redirect response
    res.statusCode = 301
    res.setHeader('Content-Type', 'text/html; charset=UTF-8')
    res.setHeader('Content-Length', Buffer.byteLength(doc))
    res.setHeader('Content-Security-Policy', "default-src 'none'")
    res.setHeader('X-Content-Type-Options', 'nosniff')
    res.setHeader('Location', loc)
    res.end(doc)
  }
}
