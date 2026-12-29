/* grammar.lex - Language acceptable tokens specification.
 * Copyright (C) 2022 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 *
 * Tokens of C11 (ISO/IEC 9899:2011, 6.4). Preprocessing is not
 * done, so preprocessing directives are rejected. */

%{

#include "front_end/lex/lex.h"
#include "front_end/lex/tok.h"
#include "util/diagnostic.h"

int yycolumn = 1;

/* Start of block comment, reported if it is not closed. */
static int comment_lineno;
static int comment_colno;

#define YY_USER_ACTION                                                   \
  lex_lineno = prev_yylineno;                                            \
  lex_colno = yycolumn;                                                  \
  if (yylineno == prev_yylineno) {                                       \
      yycolumn += yyleng;                                                \
  } else {                                                               \
    for (yycolumn = 1; yytext[yyleng - yycolumn] != '\n'; ++yycolumn) {} \
    prev_yylineno = yylineno;                                            \
  }

extern void lex_consume_token(struct token *tok);

#define LEX_CONSUME_WORD(tok_type) do {                                  \
    struct token t = {                                                   \
        .data    = strdup(yytext),                                       \
        .type    = tok_type,                                             \
        .line_no = lex_lineno,                                           \
        .col_no  = lex_colno                                             \
    };                                                                   \
    lex_consume_token(&t);                                               \
} while (0);

/* Don't include quotes to match. Lex has no lookahead in their regular
   expression engine, so we emulate it by hand.

   \note Escape sequences are kept as is. They are decoded by
         the parser. */
#define LEX_CONSUME_QUOTED_LITERAL(tok_type) do {                        \
    ++yytext;                                                            \
    struct token t = {                                                   \
        .data    = strdup(yytext),                                       \
        .type    = tok_type,                                             \
        .line_no = lex_lineno,                                           \
        .col_no  = lex_colno                                             \
    };                                                                   \
    --yytext;                                                            \
    size_t data_len = strlen(t.data);                                    \
    if (data_len > 0)                                                    \
        t.data[data_len - 1] = '\0';                                     \
    lex_consume_token(&t);                                               \
} while (0);

/* L"abc" is token with data `Labc`. */
#define LEX_CONSUME_WIDE_LITERAL(tok_type) do {                          \
    struct token t = {                                                   \
        .data    = strdup(yytext + 1),                                   \
        .type    = tok_type,                                             \
        .line_no = lex_lineno,                                           \
        .col_no  = lex_colno                                             \
    };                                                                   \
    t.data[0] = yytext[0];                                               \
    t.data[strlen(t.data) - 1] = '\0';                                   \
    lex_consume_token(&t);                                               \
} while (0);

/* Operator can have no data, since all information about it contained
   in type. */
#define LEX_CONSUME_OPERATOR(tok_type) do {                              \
    struct token t = {                                                   \
        .data    = NULL,                                                 \
        .type    = tok_type,                                             \
        .line_no = lex_lineno,                                           \
        .col_no  = lex_colno                                             \
    };                                                                   \
    lex_consume_token(&t);                                               \
} while (0);

%}
%option noyywrap nounput noinput
%option yylineno

%x C_COMMENT

D                      [0-9]
O                      [0-7]
H                      [a-fA-F0-9]
E                      ([Ee][+-]?{D}+)
FS                     [fFlL]
IS                     ((u|U)|(u|U)?(l|L|ll|LL)|(l|L|ll|LL)(u|U))
P                      ([Pp][+-]?{D}+)

/* C11 6.4.4.2 */
HEX_FLOAT              0[xX](({H}+\.?{H}*)|\.{H}+){P}{FS}?
DEC_FLOAT              (({D}+\.{D}*|\.{D}+){E}?|{D}+{E}){FS}?

%%
 int lex_lineno, lex_colno;
 int prev_yylineno = yylineno;

"/*"                   { comment_lineno = lex_lineno;
                         comment_colno = lex_colno;
                         BEGIN(C_COMMENT); }
<C_COMMENT>"*/"        { BEGIN(INITIAL); }
<C_COMMENT>\n          /* Ignore. */
<C_COMMENT>.           /* Ignore. */
<C_COMMENT><<EOF>>     { BEGIN(INITIAL);
                         weak_compile_error(comment_lineno, comment_colno,
                             "Unterminated comment"); }
"//".*                 /* Ignore. */

^[ \t]*"#"[ \t]*("line"[ \t]+)?[0-9]+([ \t]+\"[^\"\n]*\")?[ \t0-9]*  {
                         /* Line marker of preprocessor output. */
                         yylineno = lex_line_marker(yytext); }
^[ \t]*"#"[ \t]*"pragma".* { lex_pragma(yytext); }
^[ \t]*("#"|"%:").*    { weak_compile_error(lex_lineno, lex_colno,
                             "Preprocessing directives are not supported, "
                             "use the compiler driver to preprocess"); }

[ \t\v\f\r\n]          /* Ignore whitespace. */

{HEX_FLOAT}            LEX_CONSUME_WORD(TOK_FLOAT_LITERAL)
{DEC_FLOAT}            LEX_CONSUME_WORD(TOK_FLOAT_LITERAL)

0[xX]{H}+{IS}?         LEX_CONSUME_WORD(TOK_INT_LITERAL)
0[bB][01]+{IS}?        LEX_CONSUME_WORD(TOK_INT_LITERAL)
0{O}*{IS}?             LEX_CONSUME_WORD(TOK_INT_LITERAL)
[1-9]{D}*{IS}?         LEX_CONSUME_WORD(TOK_INT_LITERAL)

\"([^\"\\\n]|\\.)*\"   LEX_CONSUME_QUOTED_LITERAL(TOK_STRING_LITERAL)
\'([^\'\\\n]|\\.)+\'   LEX_CONSUME_QUOTED_LITERAL(TOK_CHAR_LITERAL)
[uUL]\"([^\"\\\n]|\\.)*\" LEX_CONSUME_WIDE_LITERAL(TOK_WIDE_STRING_LITERAL)
[uUL]\'([^\'\\\n]|\\.)+\' LEX_CONSUME_WIDE_LITERAL(TOK_WIDE_CHAR_LITERAL)

"auto"                 LEX_CONSUME_WORD(TOK_AUTO)
"bool"                 LEX_CONSUME_WORD(TOK_BOOL)
"break"                LEX_CONSUME_WORD(TOK_BREAK)
"case"                 LEX_CONSUME_WORD(TOK_CASE)
"char"                 LEX_CONSUME_WORD(TOK_CHAR)
"const"                LEX_CONSUME_WORD(TOK_CONST)
"continue"             LEX_CONSUME_WORD(TOK_CONTINUE)
"default"              LEX_CONSUME_WORD(TOK_DEFAULT)
"do"                   LEX_CONSUME_WORD(TOK_DO)
"double"               LEX_CONSUME_WORD(TOK_DOUBLE)
"else"                 LEX_CONSUME_WORD(TOK_ELSE)
"enum"                 LEX_CONSUME_WORD(TOK_ENUM)
"extern"               LEX_CONSUME_WORD(TOK_EXTERN)
"false"                LEX_CONSUME_WORD(TOK_FALSE)
"float"                LEX_CONSUME_WORD(TOK_FLOAT)
"for"                  LEX_CONSUME_WORD(TOK_FOR)
"goto"                 LEX_CONSUME_WORD(TOK_GOTO)
"if"                   LEX_CONSUME_WORD(TOK_IF)
"inline"               LEX_CONSUME_WORD(TOK_INLINE)
"int"                  LEX_CONSUME_WORD(TOK_INT)
"long"                 LEX_CONSUME_WORD(TOK_LONG)
"register"             LEX_CONSUME_WORD(TOK_REGISTER)
"restrict"             LEX_CONSUME_WORD(TOK_RESTRICT)
"return"               LEX_CONSUME_WORD(TOK_RETURN)
"short"                LEX_CONSUME_WORD(TOK_SHORT)
"signed"               LEX_CONSUME_WORD(TOK_SIGNED)
"sizeof"               LEX_CONSUME_WORD(TOK_SIZEOF)
"static"               LEX_CONSUME_WORD(TOK_STATIC)
"struct"               LEX_CONSUME_WORD(TOK_STRUCT)
"switch"               LEX_CONSUME_WORD(TOK_SWITCH)
"true"                 LEX_CONSUME_WORD(TOK_TRUE)
"typedef"              LEX_CONSUME_WORD(TOK_TYPEDEF)
"union"                LEX_CONSUME_WORD(TOK_UNION)
"unsigned"             LEX_CONSUME_WORD(TOK_UNSIGNED)
"void"                 LEX_CONSUME_WORD(TOK_VOID)
"volatile"             LEX_CONSUME_WORD(TOK_VOLATILE)
"while"                LEX_CONSUME_WORD(TOK_WHILE)
"_Alignas"             LEX_CONSUME_WORD(TOK_ALIGNAS)
"_Alignof"             LEX_CONSUME_WORD(TOK_ALIGNOF)
"_Atomic"              LEX_CONSUME_WORD(TOK_ATOMIC)
"_Bool"                LEX_CONSUME_WORD(TOK_BOOL)
"_Complex"             LEX_CONSUME_WORD(TOK_COMPLEX)
"_Generic"             LEX_CONSUME_WORD(TOK_GENERIC)
"_Imaginary"           LEX_CONSUME_WORD(TOK_IMAGINARY)
"_Noreturn"            LEX_CONSUME_WORD(TOK_NORETURN)
"_Static_assert"       LEX_CONSUME_WORD(TOK_STATIC_ASSERT)
"_Thread_local"        LEX_CONSUME_WORD(TOK_THREAD_LOCAL)
"__thread"             LEX_CONSUME_WORD(TOK_THREAD_LOCAL)

 /* GNU extensions, which may be used by headers or programs
    regardless of whether compiler pretends to be GCC. */
("__attribute"|"__attribute__") LEX_CONSUME_WORD(TOK_ATTRIBUTE)
("asm"|"__asm"|"__asm__") LEX_CONSUME_WORD(TOK_ASM)
"__extension__"        LEX_CONSUME_WORD(TOK_EXTENSION)
"__builtin_va_list"    LEX_CONSUME_WORD(TOK_BUILTIN_VA_LIST)
("__inline"|"__inline__") LEX_CONSUME_WORD(TOK_INLINE)
("__restrict"|"__restrict__") LEX_CONSUME_WORD(TOK_RESTRICT)
("__const"|"__const__") LEX_CONSUME_WORD(TOK_CONST)
("__volatile"|"__volatile__") LEX_CONSUME_WORD(TOK_VOLATILE)
("__signed"|"__signed__") LEX_CONSUME_WORD(TOK_SIGNED)
("__alignof"|"__alignof__") LEX_CONSUME_WORD(TOK_ALIGNOF)

"..."                  LEX_CONSUME_OPERATOR(TOK_ELLIPSIS)
"="                    LEX_CONSUME_OPERATOR(TOK_ASSIGN)
"/="                   LEX_CONSUME_OPERATOR(TOK_DIV_ASSIGN)
"*="                   LEX_CONSUME_OPERATOR(TOK_MUL_ASSIGN)
"%="                   LEX_CONSUME_OPERATOR(TOK_MOD_ASSIGN)
"+="                   LEX_CONSUME_OPERATOR(TOK_PLUS_ASSIGN)
"-="                   LEX_CONSUME_OPERATOR(TOK_MINUS_ASSIGN)
">>="                  LEX_CONSUME_OPERATOR(TOK_SHR_ASSIGN)
"<<="                  LEX_CONSUME_OPERATOR(TOK_SHL_ASSIGN)
"&="                   LEX_CONSUME_OPERATOR(TOK_BIT_AND_ASSIGN)
"|="                   LEX_CONSUME_OPERATOR(TOK_BIT_OR_ASSIGN)
"^="                   LEX_CONSUME_OPERATOR(TOK_XOR_ASSIGN)
"&&"                   LEX_CONSUME_OPERATOR(TOK_AND)
"||"                   LEX_CONSUME_OPERATOR(TOK_OR)
"&"                    LEX_CONSUME_OPERATOR(TOK_BIT_AND)
"|"                    LEX_CONSUME_OPERATOR(TOK_BIT_OR)
"=="                   LEX_CONSUME_OPERATOR(TOK_EQ)
"!="                   LEX_CONSUME_OPERATOR(TOK_NEQ)
">"                    LEX_CONSUME_OPERATOR(TOK_GT)
"<"                    LEX_CONSUME_OPERATOR(TOK_LT)
">="                   LEX_CONSUME_OPERATOR(TOK_GE)
"<="                   LEX_CONSUME_OPERATOR(TOK_LE)
"<<"                   LEX_CONSUME_OPERATOR(TOK_SHL)
">>"                   LEX_CONSUME_OPERATOR(TOK_SHR)
"+"                    LEX_CONSUME_OPERATOR(TOK_PLUS)
"-"                    LEX_CONSUME_OPERATOR(TOK_MINUS)
"*"                    LEX_CONSUME_OPERATOR(TOK_STAR)
"/"                    LEX_CONSUME_OPERATOR(TOK_SLASH)
"%"                    LEX_CONSUME_OPERATOR(TOK_MOD)
"++"                   LEX_CONSUME_OPERATOR(TOK_INC)
"--"                   LEX_CONSUME_OPERATOR(TOK_DEC)
"->"                   LEX_CONSUME_OPERATOR(TOK_ARROW)
"."                    LEX_CONSUME_OPERATOR(TOK_DOT)
","                    LEX_CONSUME_OPERATOR(TOK_COMMA)
":"                    LEX_CONSUME_OPERATOR(TOK_COLON)
";"                    LEX_CONSUME_OPERATOR(TOK_SEMICOLON)
"!"                    LEX_CONSUME_OPERATOR(TOK_NOT)
"~"                    LEX_CONSUME_OPERATOR(TOK_TILDE)
"?"                    LEX_CONSUME_OPERATOR(TOK_QUESTION_MARK)
"^"                    LEX_CONSUME_OPERATOR(TOK_XOR)
("["|"<:")             LEX_CONSUME_OPERATOR(TOK_OPEN_BOX_BRACKET)
("]"|":>")             LEX_CONSUME_OPERATOR(TOK_CLOSE_BOX_BRACKET)
"("                    LEX_CONSUME_OPERATOR(TOK_OPEN_PAREN)
")"                    LEX_CONSUME_OPERATOR(TOK_CLOSE_PAREN)
("{"|"<%")             LEX_CONSUME_OPERATOR(TOK_OPEN_CURLY_BRACKET)
("}"|"%>")             LEX_CONSUME_OPERATOR(TOK_CLOSE_CURLY_BRACKET)

[_a-zA-Z][_a-zA-Z0-9]* LEX_CONSUME_WORD(TOK_SYMBOL)

.                      { weak_compile_error(lex_lineno, lex_colno,
                             "Illegal character `%s`", yytext); }

%%
