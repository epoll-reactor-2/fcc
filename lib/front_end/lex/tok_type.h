/* struct tokenype.h - List of all token types.
 * Copyright (C) 2022 epoll-reactor <glibcxx.chrono@gmail.com>
 *
 * This file is distributed under the MIT license.
 */

#ifndef WEAK_COMPILER_FRONTEND_LEX_TOK_TYPE_H
#define WEAK_COMPILER_FRONTEND_LEX_TOK_TYPE_H

#include "util/compiler.h"

enum token_type {
    /** Keywords (C11, 6.4.1). `bool`, `true` and `false`
        are accepted as keywords as in C23. */
    TOK_AUTO,
    TOK_BOOL,                // _Bool, bool
    TOK_BREAK,
    TOK_CASE,
    TOK_CHAR,
    TOK_CONST,
    TOK_CONTINUE,
    TOK_DEFAULT,
    TOK_DO,
    TOK_DOUBLE,
    TOK_ELSE,
    TOK_ENUM,
    TOK_EXTERN,
    TOK_FALSE,
    TOK_FLOAT,
    TOK_FOR,
    TOK_GOTO,
    TOK_IF,
    TOK_INLINE,
    TOK_INT,
    TOK_LONG,
    TOK_REGISTER,
    TOK_RESTRICT,
    TOK_RETURN,
    TOK_SHORT,
    TOK_SIGNED,
    TOK_SIZEOF,
    TOK_STATIC,
    TOK_STRUCT,
    TOK_SWITCH,
    TOK_TRUE,
    TOK_TYPEDEF,
    TOK_UNION,
    TOK_UNSIGNED,
    TOK_VOID,
    TOK_VOLATILE,
    TOK_WHILE,
    TOK_ALIGNAS,             // _Alignas
    TOK_ALIGNOF,             // _Alignof
    TOK_ATOMIC,              // _Atomic
    TOK_COMPLEX,             // _Complex
    TOK_GENERIC,             // _Generic
    TOK_IMAGINARY,           // _Imaginary
    TOK_NORETURN,            // _Noreturn
    TOK_STATIC_ASSERT,       // _Static_assert
    TOK_THREAD_LOCAL,        // _Thread_local

    /** GNU extensions. */
    TOK_ATTRIBUTE,           // __attribute__
    TOK_ASM,                 // __asm__
    TOK_EXTENSION,           // __extension__
    TOK_BUILTIN_VA_LIST,     // __builtin_va_list

    /** Literals. */
    TOK_CHAR_LITERAL,
    TOK_INT_LITERAL,
    TOK_FLOAT_LITERAL,
    TOK_STRING_LITERAL,
    /** u, U or L literals, prefix is the first character of data. */
    TOK_WIDE_CHAR_LITERAL,
    TOK_WIDE_STRING_LITERAL,
    TOK_SYMBOL,

    /** Operators. */
    TOK_ASSIGN,              // =
    TOK_MUL_ASSIGN,          // *=
    TOK_DIV_ASSIGN,          // /=
    TOK_MOD_ASSIGN,          // %=
    TOK_PLUS_ASSIGN,         // +=
    TOK_MINUS_ASSIGN,        // -=
    TOK_SHL_ASSIGN,          // <<=
    TOK_SHR_ASSIGN,          // >>=
    TOK_BIT_AND_ASSIGN,      // &=
    TOK_BIT_OR_ASSIGN,       // |=
    TOK_XOR_ASSIGN,          // ^=
    TOK_AND,                 // &&
    TOK_OR,                  // ||
    TOK_XOR,                 // ^
    TOK_BIT_AND,             // &
    TOK_BIT_OR,              // |
    TOK_EQ,                  // ==
    TOK_NEQ,                 // !=
    TOK_GT,                  // >
    TOK_LT,                  // <
    TOK_GE,                  // >=
    TOK_LE,                  // <=
    TOK_SHL,                 // <<
    TOK_SHR,                 // >>
    TOK_PLUS,                // +
    TOK_MINUS,               // -
    TOK_STAR,                // *
    TOK_SLASH,               // /
    TOK_MOD,                 // %
    TOK_INC,                 // ++
    TOK_DEC,                 // --
    TOK_DOT,                 // .
    TOK_COMMA,               // ,
    TOK_COLON,               // :
    TOK_SEMICOLON,           // ;
    TOK_NOT,                 // !
    TOK_TILDE,               // ~
    TOK_QUESTION_MARK,       // ?
    TOK_ARROW,               // ->
    TOK_ELLIPSIS,            // ...
    TOK_OPEN_BOX_BRACKET,    // [
    TOK_CLOSE_BOX_BRACKET,   // ]
    TOK_OPEN_CURLY_BRACKET,  // {
    TOK_CLOSE_CURLY_BRACKET, // }
    TOK_OPEN_PAREN,          // (
    TOK_CLOSE_PAREN,         // )

    /** End of input. Never produced by lexer, used by parser
        to not read past the tokens array. */
    TOK_EOF
};

/** \return String representation of the token. Don't
            apply free() to the result.
   
    \note   weak_unreachable() called on unknown integer value of t. */
wur const char *tok_to_string(enum token_type t);

/** \return Token type based on its character value.
   
    \note   weak_unreachable() called on unknown char. */
wur enum token_type tok_char_to_tok(char c);

#endif // WEAK_COMPILER_FRONTEND_LEX_TOK_TYPE_H