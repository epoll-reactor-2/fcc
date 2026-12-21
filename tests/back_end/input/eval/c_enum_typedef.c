//121411216
enum color { RED, GREEN = 5, BLUE };

typedef int number;
typedef number *number_ptr;
typedef enum color color_t;

_Static_assert(BLUE == 6, "enumeration constants follow the previous one");

number twice(number x) {
    return x * 2;
}

int main() {
    color_t c = BLUE;
    number n = twice(GREEN);
    number_ptr p = &n;
    *p += c;
    long l = 3;
    short s = 4;
    double d = 0.5;
    int sizes = sizeof(int) + sizeof(char) * 10 + sizeof(number[3]) * 100;
    return n + (int) (l * s) * 100 + (d < 1.0) * 10000 + sizes * 100000;
}
