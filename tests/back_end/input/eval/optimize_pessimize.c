//1
int doit() {
    int a = 5;
    int result = 0;

    for (int i = 0; i < 3; ++i) {
        // int t = a + i;
        // ~> t9.3 = t0.0 + t2.1
        for (int j = 0; j < 4; ++j) {
            // int s = t * j;
            // ~> t11.3 = t8.3 * t4.2
            for (int k = 0; k < 5; ++k) {
                int t = a + i;
                int s = t * j;
                int r = s + k;
                result += r;
            }
        }
    }

    return result;
}

int dontdo(int a) {
    int result = 0;

    for (int i = 0; i < 3; ++i) {
        // int t = a + i;
        // ~> t9.3 = t0.0 + t2.1
        for (int j = 0; j < 4; ++j) {
            // int s = t * j;
            // ~> t11.3 = t8.3 * t4.2
            for (int k = 0; k < 5; ++k) {
                int t = a + i;
                int s = t * j;
                int r = s + k;
                result += r;
            }
        }
    }

    return result;
}

int main() {
	return doit() == dontdo(5);
}
