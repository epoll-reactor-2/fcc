//1
int strlen(char *s) {
    int n = 0;
    while (s[n] != 0) {
        ++n;
    }
    return n;
}

bool palindrome(char *s) {
	int n = strlen(s);
	for (int i = 0; i < (n / 2); ++i) {
		if (s[i] != s[(n - i) - 1]) {
			return false;
		}
	}

	return true;
}

int main() {
	char *s = "abba";
	return palindrome(s);
}
