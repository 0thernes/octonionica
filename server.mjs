// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
// OCTONIONICA — Zero-Dependency Hardened Loopback Observatory Server

import http from "node:http";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const APP_VERSION = (() => {
  try {
    return fs.readFileSync(path.join(__dirname, "VERSION"), "utf8").trim() || "1.3.0";
  } catch {
    return "1.3.0";
  }
})();

const MIME_TYPES = Object.freeze({
  ".html": "text/html; charset=utf-8",
  ".css": "text/css; charset=utf-8",
  ".js": "text/javascript; charset=utf-8",
  ".mjs": "text/javascript; charset=utf-8",
  ".json": "application/json; charset=utf-8",
  ".svg": "image/svg+xml",
  ".pdf": "application/pdf",
  ".txt": "text/plain; charset=utf-8",
});

const SECURITY_HEADERS = Object.freeze({
  "X-Content-Type-Options": "nosniff",
  "X-Frame-Options": "DENY",
  "Referrer-Policy": "no-referrer",
  "Permissions-Policy": "camera=(), microphone=(), geolocation=()",
  "Cross-Origin-Opener-Policy": "same-origin",
  "Cross-Origin-Embedder-Policy": "require-corp",
  "Content-Security-Policy":
    "default-src 'self'; script-src 'self'; style-src 'self'; img-src 'self' data:; connect-src 'self'; worker-src 'self'; object-src 'none'; base-uri 'none'; frame-ancestors 'none'",
});

export function logLine(level, event, fields = {}) {
  if (process.env.OCTONIONICA_QUIET === "1") return;
  const format = (process.env.LOG_FORMAT || "text").toLowerCase();
  if (format === "json") {
    const rec = { ts: new Date().toISOString(), level, event, ...fields };
    process.stdout.write(`${JSON.stringify(rec)}\n`);
  } else {
    const kv = Object.entries(fields)
      .map(([k, v]) => `${k}=${JSON.stringify(v)}`)
      .join(" ");
    process.stdout.write(`[${level.toUpperCase()}] ${event}${kv ? " " + kv : ""}\n`);
  }
}

export function resolveSafeFile(roots, rawUrlPath) {
  let decoded;
  try {
    decoded = decodeURIComponent(rawUrlPath.split("?")[0]);
  } catch {
    return { status: 400, error: "Malformed URI encoding" };
  }
  if (decoded.includes("\0") || decoded.includes("\\")) {
    return { status: 403, error: "Forbidden path characters" };
  }
  const cleanRel = decoded === "/" ? "index.html" : decoded.replace(/^\/+/, "");
  if (cleanRel.split("/").some((seg) => seg === "..")) {
    return { status: 403, error: "Directory traversal denied" };
  }
  for (const [prefix, rootDir] of roots) {
    let rel = cleanRel;
    if (prefix) {
      if (rel === prefix || rel === `${prefix}/`) {
        rel = "index.html";
      } else if (rel.startsWith(`${prefix}/`)) {
        rel = rel.slice(prefix.length + 1);
      } else {
        continue;
      }
    }
    const base = path.resolve(rootDir);
    const full = path.resolve(base, rel);
    const sep = path.sep;
    if (full !== base && !full.startsWith(base + sep)) {
      return { status: 403, error: "Path escapes root jail" };
    }
    try {
      const realBase = fs.realpathSync(base);
      const stat = fs.statSync(full);
      if (stat.isFile()) {
        const realFull = fs.realpathSync(full);
        if (realFull !== realBase && !realFull.startsWith(realBase + sep)) {
          return { status: 403, error: "Symlink escapes root jail" };
        }
        return { status: 200, filePath: realFull };
      }
      if (stat.isDirectory()) {
        const idx = path.join(full, "index.html");
        if (fs.existsSync(idx) && fs.statSync(idx).isFile()) {
          const realIdx = fs.realpathSync(idx);
          if (realIdx !== realBase && !realIdx.startsWith(realBase + sep)) {
            return { status: 403, error: "Symlink escapes root jail" };
          }
          return { status: 200, filePath: realIdx };
        }
      }
    } catch (err) {
      if (err && err.code && err.code !== "ENOENT" && err.code !== "ENOTDIR") {
        return { status: 500, error: `I/O error (${err.code})` };
      }
    }
  }
  return { status: 404, error: "Not found" };
}

export function createObservatoryServer(options = {}) {
  const webRoot = options.webRoot || path.join(__dirname, "src", "web");
  const engineRoot = options.engineRoot || path.join(__dirname, "src", "engine");
  const blueprintRoot = options.blueprintRoot || path.join(__dirname, "_site", "blueprint");
  const readFileFn = options.readFileFn || fs.readFile;

  const roots = [
    ["engine", engineRoot],
    ["blueprint", blueprintRoot],
    ["", webRoot],
  ];

  const server = http.createServer((req, res) => {
    const method = req.method || "GET";
    const urlPath = req.url || "/";
    if (method !== "GET" && method !== "HEAD") {
      res.writeHead(405, { ...SECURITY_HEADERS, "Content-Type": "text/plain; charset=utf-8", Allow: "GET, HEAD" });
      res.end("Method Not Allowed\n");
      return;
    }

    if (urlPath === "/healthz" || urlPath.startsWith("/healthz?")) {
      const payload = JSON.stringify({
        status: "ok",
        service: "octonionica-observatory",
        version: APP_VERSION,
        pillars: 6,
      });
      res.writeHead(200, { ...SECURITY_HEADERS, "Content-Type": "application/json; charset=utf-8" });
      res.end(method === "HEAD" ? "" : payload);
      return;
    }

    const resolved = resolveSafeFile(roots, urlPath);
    if (resolved.status !== 200) {
      res.writeHead(resolved.status, { ...SECURITY_HEADERS, "Content-Type": "text/plain; charset=utf-8" });
      res.end(`${resolved.error}\n`);
      return;
    }

    readFileFn(resolved.filePath, (err, data) => {
      if (err) {
        logLine("error", "file_read_error", { code: err.code || "ERR", path: urlPath });
        res.writeHead(500, { ...SECURITY_HEADERS, "Content-Type": "text/plain; charset=utf-8" });
        res.end("Internal Server Error\n");
        return;
      }
      const ext = path.extname(resolved.filePath).toLowerCase();
      const mime = MIME_TYPES[ext] || "application/octet-stream";
      res.writeHead(200, {
        ...SECURITY_HEADERS,
        "Content-Type": mime,
        "Cache-Control": "no-store",
      });
      res.end(method === "HEAD" ? "" : data);
    });
  });
  server.requestTimeout = 10_000;
  server.headersTimeout = 5_000;
  server.keepAliveTimeout = 5_000;
  return server;
}

const isMain = process.argv[1] && path.resolve(process.argv[1]) === __filename;
if (isMain) {
  const host = process.env.HOST || "127.0.0.1";
  const port = Number(process.env.PORT || 4173);
  if (!Number.isInteger(port) || port < 0 || port > 65535) {
    logLine("error", "invalid_port", { port: process.env.PORT });
    process.exit(1);
  }
  const server = createObservatoryServer();
  server.listen(port, host, () => {
    const addr = server.address();
    const boundPort = typeof addr === "object" && addr ? addr.port : port;
    logLine("info", "server_listening", { url: `http://${host}:${boundPort}/`, healthz: `http://${host}:${boundPort}/healthz` });
  });
  const shutdown = (signal) => {
    logLine("info", "server_shutdown", { signal });
    server.close(() => process.exit(0));
    setTimeout(() => process.exit(0), 2000).unref();
  };
  process.on("SIGINT", () => shutdown("SIGINT"));
  process.on("SIGTERM", () => shutdown("SIGTERM"));
}
