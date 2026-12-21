if ! test -f Compiler; then
	echo "Required 'Compiler' binary"
	exit 1
fi

echo "Type empty line to compile and show LLVM IR"

while :; do
	echo "> "
	line="~"
	until [ "$line" = "" ]
	do
	   read line
	   echo $line >> input.c
	done
	./Compiler -i input.c -dump-llvm
	rm -rf input.c
done
