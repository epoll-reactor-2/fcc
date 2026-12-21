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
all: $(OBJ)

$(OBJ): $(SRC)
	@echo [CC] $(@F)
	@$(CC) $(CFLAGS) $(@:.o=.c) -o ../build/bin/$(notdir $(@:.o=)) $(LDFLAGS)
	@ln -sf $(notdir $(@:.o=)) ../build/bin/fcc