//fun main():
//       0:   ret 500
int main() {
    int table[3];
    table[0] = 10;
    table[1] = 20;
    table[2] = 30;
    int k = 1;
    int x = table[k] + table[k + 1];
    return x * table[0];
}
