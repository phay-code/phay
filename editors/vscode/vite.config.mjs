import { svelte } from "@sveltejs/vite-plugin-svelte";
import { defineConfig } from "vite";

export default defineConfig({
    plugins: [svelte()],
    // The extension owns the HTML shell and loads this local bundle in a webview.
    build: {
        outDir: "out/webview",
        emptyOutDir: true,
        target: "es2022",
        sourcemap: true,
        lib: {
            entry: "src/webview/syntax-tree.ts",
            formats: ["es"],
            fileName: () => "syntax-tree.js",
        },
    },
});
