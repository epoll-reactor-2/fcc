make || exit
(cd build; LD_LIBRARY_PATH=./lib ./bin/dom_test)

for f in build/outputs/dom/*.dot; do
    echo "Creating $f.png..."
    dot -Tpng $f > $f.png
done

swiv build/outputs/dom/*.png
