#!/usr/bin/env bash
# Elaborate one Lean file inside the project environment, hiding lake's remote-URL notices.
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")/.."
lake env lean "$@" 2>&1 | grep -v -E '^info: .*remote URL changed|^  (old|new): https://'
