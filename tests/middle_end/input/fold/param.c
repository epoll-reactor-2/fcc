//fun main(int t0, int t1):
//       0:   int t2
//       1:   t2 = 10
//       2:   int t3
//       3:   t3 = 12
//       4:   int t4
//       5:   t4 = t0 * 12
//       6:   int t5
//       7:   t5 = t4 + t1
//       8:   ret t5 << 10
int main(int a, int b)
{
    int k = 10;

    return a * (k + 2) + b << k;
}