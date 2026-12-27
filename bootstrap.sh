#!/bin/bash
set -e

build() {
    local stage=$1 cc=$2

    make clean
    make CC="$cc" -j"$(nproc)"

    rm -rf "$stage"
    mkdir -p "$stage/bin" "$stage/lib"
    cp build/bin/fcc "$stage/bin/"
    cp build/lib/libweak_compiler.so "$stage/lib/"
}

build stage0 gcc
build stage1 "$PWD/stage0/bin/fcc"