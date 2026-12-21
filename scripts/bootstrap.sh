#!/bin/bash
# bootstrap.sh - Compile the compiler with itself.
#
# Usage: scripts/bootstrap.sh [fcc]
#
# Every source of the compiler is compiled with fcc (build/bin/fcc
# by default) into build/bootstrap, then the objects are linked.
# Compilation goes on after errors, and the first diagnostic of each
# failed file is printed, to see what is missing for bootstrap.

ROOT=$(cd "$(dirname "$0")/.." && pwd)
FCC=${1:-$ROOT/build/bin/fcc}
OUT=$ROOT/build/bootstrap
# Optimization level, -O0 by default: IR optimizations are off.
OPT=${OPT:--O0}
CFLAGS="-I$ROOT/lib -I$ROOT/tests -D CONFIG_USE_BACKEND_X86_64 $OPT -Wall"

mkdir -p "$OUT"

SRC=$(cd "$ROOT" && find lib -name '*.c' | grep -v 'back_end/eval.c' | sort)
SRC="$SRC build/src/lex.yy.c compiler/compiler.c"

ok=0
failed=0
objects=()

for src in $SRC; do
    obj=$OUT/$(echo "$src" | tr '/' '_' | sed 's/\.c$/.o/')
    log=$obj.log
    if "$FCC" $CFLAGS -c "$ROOT/$src" -o "$obj" > "$log" 2>&1; then
        ok=$((ok + 1))
        objects+=("$obj")
        printf '  OK    %s\n' "$src"
    else
        failed=$((failed + 1))
        printf '  FAIL  %s: %s\n' "$src" "$(grep -m1 -E 'E<|error' "$log" | sed "s|$ROOT/||")"
    fi
done

echo
echo "Compiled: $ok, failed: $failed"

if [ "$failed" -eq 0 ]; then
    "$FCC" "${objects[@]}" -lfl -o "$OUT/fcc" && echo "Linked: $OUT/fcc"
fi
