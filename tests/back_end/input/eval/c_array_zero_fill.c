//126
/* Large and multidimensional local array initializers. */
int main(void) {
    unsigned char consts[4][4096] = {0};
    int m[3][3] = { { 1, 2 }, { 0, 5 } };
    char *ptrs[100] = { "a" };
    int sum = 0;
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4096; ++j)
            sum += consts[i][j];
    return sum + m[0][1] * 10 + m[1][1] + m[2][2] + (ptrs[99] == 0) * 100 + (ptrs[0][0] == 'a');
}
