//E<3:1>: Declaration's signature mismatch
extern int rand (void) __attribute__ ((__nothrow__));
int rand(int n);

int main(void) { int i = 0; return rand(i); }