# Compiler

Written from scratch C compiler with RISC-V/x86-64 backends and middle-end optimizations.

## Features

- C11 front end (subset, see below)
- Flexible and simple IR
- AST lowering (e.g. C++-like range-based for loop)
- IR optimizations based on SSA
- Easy machanism for adding new ISA's

## Example

Source

```
int main() {
    int a = 10;
    int b = a + 5;
    return b;
}

```

AST

```
$ compiler <file> --dump-ast

CompoundStmt <line:0, col:0>
  FunctionDecl <line:2, col:1>
    FunctionDeclRetType <line:2, col:1> int
    FunctionDeclName <line:2, col:1> `main`
    FunctionDeclArgs <line:2, col:1>
    FunctionDeclBody <line:2, col:1>
      CompoundStmt <line:2, col:12>
        VarDecl <line:3, col:5> int `a`
          Number <line:3, col:13> 10
        VarDecl <line:4, col:5> int `b`
          BinaryOperator <line:4, col:15> +
            Symbol <line:4, col:13> `a`
            Number <line:4, col:17> 5
        ReturnStmt <line:5, col:5>
          Symbol <line:5, col:12> `b`
```

IR & assembly

```
$ compiler <file> --godbolt

                       | _start:                     | 48 83 c4 f0              add    $0xfffffffffffffff0,%rsp
                       |                             | e8 21 00 00 00           call   40102a <main>
                       |                             | 89 04 24                 mov    %eax,(%rsp)
                       |                             | bf 01 00 00 00           mov    $0x1,%edi
                       |                             | 48 89 e6                 mov    %rsp,%rsi
                       |                             | ba 04 00 00 00           mov    $0x4,%edx
                       |                             | b8 01 00 00 00           mov    $0x1,%eax
                       |                             | 0f 05                    syscall
                       |                             | 48 31 ff                 xor    %rdi,%rdi
                       |                             | b8 3c 00 00 00           mov    $0x3c,%eax
                       |                             | 0f 05                    syscall
-----------------------+-----------------------------+-----------------------------------------------------------------
//15                   |                             | 
int main() {           | fun main():                 | 48 83 c4 e8              add    $0xffffffffffffffe8,%rsp
                       |                             | 4c 89 24 24              mov    %r12,(%rsp)
                       |                             | 4c 89 6c 24 08           mov    %r13,0x8(%rsp)
-----------------------+-----------------------------+-----------------------------------------------------------------
                       |        0: int t0            | 
                       |        3: int t2            | 
                       |        2: int t1            | 
    int a = 10;        |        1: t0.0 = 10         | 41 bd 0a 00 00 00        mov    $0xa,%r13d
-----------------------+-----------------------------+-----------------------------------------------------------------
    int b = a + 5;     |        4: t2.0 = t0 + 5     | 4d 8d 65 05              lea    0x5(%r13),%r12
                       |                             | 4d 63 e4                 movslq %r12d,%r12
-----------------------+-----------------------------+-----------------------------------------------------------------
                       |        5: t1.0 = t2         | 4d 89 e5                 mov    %r12,%r13
-----------------------+-----------------------------+-----------------------------------------------------------------
    return b;          |        6: ret t1            | 4c 89 e8                 mov    %r13,%rax
-----------------------+-----------------------------+-----------------------------------------------------------------
}                      |                             | 4c 8b 24 24              mov    (%rsp),%r12
                       |                             | 4c 8b 6c 24 08           mov    0x8(%rsp),%r13
                       |                             | 48 83 c4 18              add    $0x18,%rsp
                       |                             | c3                       ret
-----------------------+-----------------------------+-----------------------------------------------------------------
```
