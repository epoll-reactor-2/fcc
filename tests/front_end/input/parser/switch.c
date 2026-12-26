//CompoundStmt <line:0, col:0>
//  FunctionDecl <line:96, col:1>
//    FunctionDeclRetType <line:96, col:1> int
//    FunctionDeclName <line:96, col:1> `switch_i`
//    FunctionDeclArgs <line:96, col:1>
//      CompoundStmt <line:96, col:19>
//        VarDecl <line:96, col:14> int `x`
//    FunctionDeclBody <line:96, col:1>
//      CompoundStmt <line:96, col:21>
//        SwitchStmt <line:97, col:5>
//          SwitchStmtCondition <line:97, col:13>
//            Symbol <line:97, col:13> `x`
//          SwitchStmtBody <line:97, col:16>
//            CompoundStmt <line:97, col:16>
//              CaseStmt <line:98, col:5>
//                Number <line:98, col:10> 0
//                CompoundStmt <line:98, col:5>
//                  ReturnStmt <line:99, col:9>
//                    Number <line:99, col:16> 1
//              CaseStmt <line:100, col:5>
//                Number <line:100, col:10> 2
//                CompoundStmt <line:100, col:5>
//                  ReturnStmt <line:101, col:9>
//                    Number <line:101, col:16> 2
//              CaseStmt <line:102, col:5>
//                Number <line:102, col:10> 11184810
//                CompoundStmt <line:102, col:5>
//                  ReturnStmt <line:103, col:9>
//                    Number <line:103, col:16> 16777215
//              CaseStmt <line:104, col:5>
//                Number <line:104, col:10> -1
//                CompoundStmt <line:104, col:5>
//                  ReturnStmt <line:105, col:9>
//                    ImplicitCastExpr <line:105, col:9> -> int
//                      ImplicitCastExpr <line:105, col:16> -> unsigned int
//                        Number <line:105, col:16> 4294967295
//              DefaultStmt <line:106, col:5>
//                CompoundStmt <line:106, col:5>
//                  ReturnStmt <line:107, col:9>
//                    Number <line:107, col:16> -1
//        ReturnStmt <line:109, col:5>
//          Number <line:109, col:12> 0
//    FunctionDecl <line:112, col:1>
//      FunctionDeclRetType <line:112, col:1> unsigned long
//      FunctionDeclName <line:112, col:1> `switch_ull`
//      FunctionDeclArgs <line:112, col:1>
//        CompoundStmt <line:112, col:51>
//          VarDecl <line:112, col:31> unsigned long `x`
//      FunctionDeclBody <line:112, col:1>
//        CompoundStmt <line:112, col:53>
//          SwitchStmt <line:113, col:5>
//            SwitchStmtCondition <line:113, col:13>
//              Symbol <line:113, col:13> `x`
//            SwitchStmtBody <line:113, col:16>
//              CompoundStmt <line:113, col:16>
//                CaseStmt <line:114, col:5>
//                  ImplicitCastExpr <line:114, col:10> -> unsigned long
//                    Number <line:114, col:10> 0
//                  CompoundStmt <line:114, col:5>
//                    ReturnStmt <line:115, col:9>
//                      Number <line:115, col:16> 1
//                CaseStmt <line:116, col:5>
//                  ImplicitCastExpr <line:116, col:10> -> unsigned long
//                    Number <line:116, col:10> 2
//                  CompoundStmt <line:116, col:5>
//                    ReturnStmt <line:117, col:9>
//                      Number <line:117, col:16> 2
//                CaseStmt <line:118, col:5>
//                  ImplicitCastExpr <line:118, col:10> -> unsigned long
//                    Number <line:118, col:10> 2863311534
//                  CompoundStmt <line:118, col:5>
//                    ReturnStmt <line:119, col:9>
//                      ImplicitCastExpr <line:119, col:9> -> unsigned long
//                        ImplicitCastExpr <line:119, col:16> -> unsigned int
//                          Number <line:119, col:16> 4294967294
//                CaseStmt <line:120, col:5>
//                  ImplicitCastExpr <line:120, col:10> -> unsigned long
//                    Number <line:120, col:10> 4294967295
//                  CompoundStmt <line:120, col:5>
//                    ReturnStmt <line:121, col:10>
//                      ImplicitCastExpr <line:121, col:17> -> unsigned long
//                        Number <line:121, col:17> 4294967295
//                CaseStmt <line:122, col:5>
//                  ImplicitCastExpr <line:122, col:10> -> unsigned long
//                    Number <line:122, col:10> 72057594037927935
//                  CompoundStmt <line:122, col:5>
//                    ReturnStmt <line:123, col:9>
//                      ImplicitCastExpr <line:123, col:16> -> unsigned long
//                        Number <line:123, col:16> -1
//                DefaultStmt <line:124, col:5>
//                  CompoundStmt <line:124, col:5>
//                    ReturnStmt <line:125, col:9>
//                      Number <line:125, col:16> -1
//          ReturnStmt <line:127, col:5>
//            Number <line:127, col:12> 0
int switch_i(int x) {
    switch (x) {
    case 0:
        return 1;
    case 2:
        return 2;
    case 0xAAAAAA:
        return 0xFFFFFF;
    case 0xFFFFFFFF:
        return 0xFFFFFFFF;
    default:
        return -1;
    }
    return 0;
}

unsigned long long switch_ull(unsigned long long x) {
    switch (x) {
    case 0:
        return 1;
    case 2:
        return 2;
    case 0xAAAAAAAE:
        return 0xFFFFFFFE;
    case 0xFFFFFFFFULL:
         return 0xFFFFFFFFULL;
    case 0xFFFFFFFFFFFFFFULL:
        return 0xFFFFFFFFFFFFFFFFULL;
    default:
        return -1;
    }
    return 0;
}