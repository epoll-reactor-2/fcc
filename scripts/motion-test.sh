make || exit
(
    cd build
    LD_LIBRARY_PATH=./lib ./bin/opt_test
)
