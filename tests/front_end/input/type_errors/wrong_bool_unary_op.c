//E<8:5>: Cannot apply `--` to boolean
int main() {
    int num = 0;
    --num;
    char sym = 'a';
    --sym;
    _Bool val = 1;
    --val;
    return 0;
}
