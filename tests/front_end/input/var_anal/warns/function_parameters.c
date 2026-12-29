//W<5:45>: Variable `fourth` is never used
//W<5:32>: Variable `third` is never used
//W<5:19>: Variable `second` is never used
//W<5:8>: Variable `first` is never used
void f(int first, char second, char *third, _Bool fourth) {}

int main() {
    f(0, 'a', "aaa", 0);
    return 0;
}
