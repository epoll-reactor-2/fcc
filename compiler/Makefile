##################################
# Compiler flags                 #
##################################
CFLAGS  = -I../tests -I../lib -Wall -Wextra
# Driver is used as CC by build systems, so it finds the
# library without LD_LIBRARY_PATH.
LDFLAGS = -L../build/lib -lweak_compiler -lfl -Wl,-rpath,'$$ORIGIN/../lib'
BIN     = weak_compiler
SRC     = compiler.c
OBJ     = $(SRC:.c=.o)

EXAMINE_SRC = compiler_examine.c
EXAMINE_OBJ = $(EXAMINE_SRC:.c=.o)

ifeq ($(USE_BACKEND_EVAL), 1)
CFLAGS += -D CONFIG_USE_BACKEND_EVAL
endif # USE_BACKEND_EVAL

ifeq ($(USE_BACKEND_RISC_V), 1)
CFLAGS += -D CONFIG_USE_BACKEND_RISC_V
endif # USE_BACKEND_RISC_V

ifeq ($(USE_BACKEND_X86_64), 1)
CFLAGS += -D CONFIG_USE_BACKEND_X86_64
endif # USE_BACKEND_X86_64

##################################
# Targets                        #
##################################
all: $(OBJ) $(EXAMINE_OBJ)

$(OBJ): $(SRC) prelude.h
	@echo [CC] $(@F)
	@$(CC) $(CFLAGS) $(@:.o=.c) -o ../build/bin/fcc $(LDFLAGS)
	@mkdir -p ../build/lib/fcc
	@cp prelude.h ../build/lib/fcc/prelude.h

$(EXAMINE_OBJ): $(EXAMINE_SRC)
	@echo [CC] $(@F)
	@$(CC) $(CFLAGS) $< -o ../build/bin/fcc-examine $(LDFLAGS)
