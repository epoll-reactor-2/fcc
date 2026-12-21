//CompoundStmt <line:0, col:0>
//  StructDecl <line:110, col:1> `a`
//    CompoundStmt <line:110, col:1>
//      StructDecl <line:111, col:3> `b`
//        CompoundStmt <line:111, col:3>
//          VarDecl <line:112, col:5> int `first`
//          VarDecl <line:113, col:5> int `second`
//      VarDecl <line:111, col:3> struct b `bb`
//      VarDecl <line:115, col:3> struct a **** `aa`
//  FunctionProtoDecl <line:118, col:1>
//    FunctionProtoRetType <line:118, col:1> int
//    FunctionProtoName <line:118, col:1> `a`
//    FunctionProtoArgs <line:118, col:1>
//      CompoundStmt <line:118, col:10>
//        VarDecl <line:118, col:7> int ``
//  FunctionProtoDecl <line:118, col:1>
//    FunctionProtoRetType <line:118, col:1> int
//    FunctionProtoName <line:118, col:1> `b`
//    FunctionProtoArgs <line:118, col:1>
//      CompoundStmt <line:118, col:18>
//        VarDecl <line:118, col:15> int ``
//  FunctionProtoDecl <line:118, col:1>
//    FunctionProtoRetType <line:118, col:1> int
//    FunctionProtoName <line:118, col:1> `c`
//    FunctionProtoArgs <line:118, col:1>
//      CompoundStmt <line:118, col:26>
//        VarDecl <line:118, col:23> int ``
//  FunctionProtoDecl <line:118, col:1>
//    FunctionProtoRetType <line:118, col:1> int
//    FunctionProtoName <line:118, col:1> `d`
//    FunctionProtoArgs <line:118, col:1>
//      CompoundStmt <line:118, col:34>
//        VarDecl <line:118, col:31> int ``
//  FunctionProtoDecl <line:118, col:1>
//    FunctionProtoRetType <line:118, col:1> int
//    FunctionProtoName <line:118, col:1> `e`
//    FunctionProtoArgs <line:118, col:1>
//      CompoundStmt <line:118, col:42>
//        VarDecl <line:118, col:39> int ``
//  FunctionProtoDecl <line:118, col:1>
//    FunctionProtoRetType <line:118, col:1> int
//    FunctionProtoName <line:118, col:1> `f`
//    FunctionProtoArgs <line:118, col:1>
//      CompoundStmt <line:118, col:50>
//        VarDecl <line:118, col:47> int ``
//  FunctionDecl <line:120, col:1>
//    FunctionDeclRetType <line:120, col:1> int
//    FunctionDeclName <line:120, col:1> `main`
//    FunctionDeclArgs <line:120, col:1>
//    FunctionDeclBody <line:120, col:1>
//      CompoundStmt <line:120, col:12>
//        VarDecl <line:121, col:3> struct a * `object`
//        ArrayDecl <line:122, col:3> int [2] `args`
//        BinaryOperator <line:123, col:11> =
//          ArrayAccess <line:123, col:3> `args`
//            Number <line:123, col:8> 0
//          StructMember <line:123, col:14>
//            Prefix UnaryOperator <line:123, col:14> *
//              Prefix UnaryOperator <line:123, col:16> *
//                Prefix UnaryOperator <line:123, col:18> *
//                  Prefix UnaryOperator <line:123, col:20> *
//                    StructMember <line:123, col:21>
//                      Prefix UnaryOperator <line:123, col:27> *
//                        Symbol <line:123, col:21> `object`
//                      Symbol <line:123, col:29> `aa`
//            StructMember <line:123, col:36>
//              Symbol <line:123, col:36> `bb`
//              Symbol <line:123, col:39> `first`
//        BinaryOperator <line:124, col:11> =
//          ArrayAccess <line:124, col:3> `args`
//            Number <line:124, col:8> 1
//          StructMember <line:124, col:14>
//            Prefix UnaryOperator <line:124, col:14> *
//              Prefix UnaryOperator <line:124, col:16> *
//                Prefix UnaryOperator <line:124, col:18> *
//                  Prefix UnaryOperator <line:124, col:20> *
//                    StructMember <line:124, col:21>
//                      Prefix UnaryOperator <line:124, col:27> *
//                        Symbol <line:124, col:21> `object`
//                      Symbol <line:124, col:29> `aa`
//            StructMember <line:124, col:36>
//              Symbol <line:124, col:36> `bb`
//              Symbol <line:124, col:39> `second`
//        ReturnStmt <line:125, col:3>
//          FunctionCall <line:125, col:10> `a`
//            FunctionCallArgs <line:125, col:10>
//              CompoundStmt <line:125, col:10>
//                FunctionCall <line:125, col:12> `b`
//                  FunctionCallArgs <line:125, col:12>
//                    CompoundStmt <line:125, col:12>
//                      FunctionCall <line:125, col:14> `c`
//                        FunctionCallArgs <line:125, col:14>
//                          CompoundStmt <line:125, col:14>
//                            FunctionCall <line:125, col:16> `d`
//                              FunctionCallArgs <line:125, col:16>
//                                CompoundStmt <line:125, col:16>
//                                  FunctionCall <line:125, col:18> `e`
//                                    FunctionCallArgs <line:125, col:18>
//                                      CompoundStmt <line:125, col:18>
//                                        FunctionCall <line:125, col:20> `f`
//                                          FunctionCallArgs <line:125, col:20>
//                                            CompoundStmt <line:125, col:20>
//                                              BinaryOperator <line:125, col:32> +
//                                                Prefix UnaryOperator <line:125, col:22> ++
//                                                  ArrayAccess <line:125, col:24> `args`
//                                                    Number <line:125, col:29> 0
//                                                Prefix UnaryOperator <line:125, col:34> --
//                                                  ArrayAccess <line:125, col:36> `args`
//                                                    Number <line:125, col:41> 1
struct a {
  struct b {
    int first;
    int second;
  } bb;
  struct a ****aa;
};

int a(int), b(int), c(int), d(int), e(int), f(int);

int main() {
  struct a *object;
  int args[2];
  args[0] = (*(*(*(*object->aa)))).bb.first;
  args[1] = (*(*(*(*object->aa)))).bb.second;
  return a(b(c(d(e(f(++args[0] + --args[1]))))));
}
