//CompoundStmt <line:0, col:0>
//  FunctionDecl <line:126, col:1>
//    FunctionDeclRetType <line:126, col:1> int
//    FunctionDeclName <line:126, col:1> `main`
//    FunctionDeclArgs <line:126, col:1>
//    FunctionDeclBody <line:126, col:1>
//      CompoundStmt <line:126, col:12>
//        VarDecl <line:127, col:5> int `i`
//          Number <line:127, col:13> 0
//        VarDecl <line:128, col:5> int `j`
//        IfStmt <line:129, col:5>
//          IfStmtCondition <line:129, col:9>
//            Symbol <line:129, col:9> `i`
//          IfStmtThenBody <line:130, col:9>
//            CompoundStmt <line:130, col:9>
//              BinaryOperator <line:130, col:11> =
//                Symbol <line:130, col:9> `i`
//                Number <line:130, col:13> 1
//          IfStmtElseBody <line:131, col:10>
//            CompoundStmt <line:131, col:10>
//              IfStmt <line:131, col:10>
//                IfStmtCondition <line:131, col:16>
//                  BinaryOperator <line:131, col:16> ==
//                    Symbol <line:131, col:14> `i`
//                    Number <line:131, col:19> 2
//                IfStmtThenBody <line:132, col:9>
//                  CompoundStmt <line:132, col:9>
//                    BinaryOperator <line:132, col:11> =
//                      Symbol <line:132, col:9> `i`
//                      Number <line:132, col:13> 3
//                IfStmtElseBody <line:134, col:9>
//                  CompoundStmt <line:134, col:9>
//        WhileStmt <line:135, col:5>
//          WhileStmtCond <line:135, col:14>
//            BinaryOperator <line:135, col:14> <
//              Symbol <line:135, col:12> `i`
//              Number <line:135, col:16> 10
//          WhileStmtBody <line:136, col:9>
//            CompoundStmt <line:136, col:9>
//              Prefix UnaryOperator <line:136, col:9> ++
//                Symbol <line:136, col:11> `i`
//        DoWhileStmt <line:137, col:5>
//          DoWhileStmtBody <line:138, col:9>
//            CompoundStmt <line:138, col:9>
//              Prefix UnaryOperator <line:138, col:9> --
//                Symbol <line:138, col:11> `i`
//          DoWhileStmtCond <line:139, col:14>
//            BinaryOperator <line:139, col:14> >
//              Symbol <line:139, col:12> `i`
//              Number <line:139, col:16> 0
//        ForStmt <line:140, col:5>
//          ForStmtInit <line:140, col:12>
//            CompoundStmt <line:140, col:12>
//              BinaryOperator <line:140, col:12> =
//                Symbol <line:140, col:10> `i`
//                Number <line:140, col:14> 0
//              BinaryOperator <line:140, col:19> =
//                Symbol <line:140, col:17> `j`
//                Number <line:140, col:21> 10
//          ForStmtCondition <line:140, col:27>
//            BinaryOperator <line:140, col:27> <
//              Symbol <line:140, col:25> `i`
//              Symbol <line:140, col:29> `j`
//          ForStmtIncrement <line:140, col:32>
//            CompoundStmt <line:140, col:32>
//              Prefix UnaryOperator <line:140, col:32> ++
//                Symbol <line:140, col:34> `i`
//              Prefix UnaryOperator <line:140, col:37> --
//                Symbol <line:140, col:39> `j`
//          ForStmtBody <line:141, col:9>
//            CompoundStmt <line:141, col:9>
//              ContinueStmt <line:141, col:9>
//        ForStmt <line:142, col:5>
//          ForStmtBody <line:143, col:9>
//            CompoundStmt <line:143, col:9>
//              BreakStmt <line:143, col:9>
//        CompoundStmt <line:144, col:5>
//          VarDecl <line:144, col:10> int `k`
//            Number <line:144, col:18> 0
//          VarDecl <line:144, col:10> int `l`
//            Number <line:144, col:25> 1
//          ForStmt <line:144, col:5>
//            ForStmtCondition <line:144, col:30>
//              BinaryOperator <line:144, col:30> <
//                Symbol <line:144, col:28> `k`
//                Symbol <line:144, col:32> `l`
//            ForStmtIncrement <line:144, col:35>
//              Prefix UnaryOperator <line:144, col:35> ++
//                Symbol <line:144, col:37> `k`
//            ForStmtBody <line:144, col:40>
//              CompoundStmt <line:144, col:40>
//        SwitchStmt <line:145, col:5>
//          SwitchStmtCondition <line:145, col:13>
//            Symbol <line:145, col:13> `i`
//          SwitchStmtBody <line:145, col:16>
//            CompoundStmt <line:145, col:16>
//              CaseStmt <line:146, col:5>
//                Number <line:146, col:10> 0
//                CompoundStmt <line:146, col:5>
//              CaseStmt <line:147, col:5>
//                Number <line:147, col:10> 2
//                CompoundStmt <line:147, col:5>
//                  BinaryOperator <line:148, col:11> =
//                    Symbol <line:148, col:9> `i`
//                    Number <line:148, col:13> 5
//                  BreakStmt <line:149, col:9>
//              DefaultStmt <line:150, col:5>
//                CompoundStmt <line:150, col:5>
//                  BinaryOperator <line:151, col:11> =
//                    Symbol <line:151, col:9> `i`
//                    Number <line:151, col:13> 6
//              CaseStmt <line:152, col:5>
//                Number <line:152, col:10> 3
//                CompoundStmt <line:152, col:5>
//                  CompoundStmt <line:152, col:13>
//                    VarDecl <line:153, col:9> int `scoped`
//                      Number <line:153, col:22> 7
//                    BinaryOperator <line:154, col:11> =
//                      Symbol <line:154, col:9> `i`
//                      Symbol <line:154, col:13> `scoped`
//        CompoundStmt <line:157, col:5>
//        ReturnStmt <line:160, col:5>
//          Symbol <line:160, col:12> `i`
/* Statements of C. Bodies of selection and iteration
   statements are always compound statements. */
int main() {
    int i = 0;
    int j;
    if (i)
        i = 1;
    else if (i == 2)
        i = 3;
    else
        ;
    while (i < 10)
        ++i;
    do
        --i;
    while (i > 0);
    for (i = 0, j = 10; i < j; ++i, --j)
        continue;
    for (;;)
        break;
    for (int k = 0, l = 1; k < l; ++k) {}
    switch (i) {
    case 0:
    case 1 + 1:
        i = 5;
        break;
    default:
        i = 6;
    case 3: {
        int scoped = 7;
        i = scoped;
    }
    }
    {
        ;
    }
    return i;
}
