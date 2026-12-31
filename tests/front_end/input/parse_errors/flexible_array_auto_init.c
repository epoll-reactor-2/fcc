//E<3:23>: Initialization of flexible array member of automatic object
struct s { int n; int a[]; };
int main() { struct s x = { 1, { 2, 3 } }; return x.n; }
