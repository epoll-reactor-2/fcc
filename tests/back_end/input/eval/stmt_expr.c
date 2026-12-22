//1451
/* GNU statement expressions: value of the last statement,
   locals inside, conditional evaluation, void ones. */
int calls = 0;

int next() {
    calls = calls + 1;
    return calls;
}

int main() {
    int arr[3] = {5, 6, 7};
    int x = ({ int t = next(); t * 10; });
    int y = arr[1] + ({ int k = arr[2]; k + 1; });
    int z = 0;
    for (int i = 0; i < 3; ++i)
        z += (i > 0 && ({ int q = arr[i]; next(); q > 5; })) ? 1 : 0;
    ({ z += 100; });
    /* 1000 + 140 + 102 + 300 - 91 */
    return x * 100 + y * 10 + z + calls * 100 - 91;
}
