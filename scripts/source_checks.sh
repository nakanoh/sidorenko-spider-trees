#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
for dir in audit/spider audit/spider/balanced; do
  for name in verify crosscheck tamper; do
    echo "python3 -B $dir/$name.py"
    python3 -B "$dir/$name.py"
  done
done
