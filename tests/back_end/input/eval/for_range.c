//15
int main() {
    int array[5];
    int seq = 1;

    for (int *i : array) {
        *i = seq;
        ++seq;
    }

    int sum = 0;
    for (int *i : array) {
    	sum += *i;
    }

    return sum;
}