/* gcc -mavx2 */
#include <emmintrin.h>
#include <immintrin.h>

int popcnt_si128(__m128i x)
{
    const __m128i lut =  _mm_setr_epi8(0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4);
    const __m128i mask = _mm_set1_epi8(0x0F);

    __m128i lo  = _mm_and_si128(x, mask);
    __m128i hi  = _mm_and_si128(_mm_srli_epi16(x, 4), mask);
    __m128i cnt = _mm_add_epi8(_mm_shuffle_epi8(lut, lo), _mm_shuffle_epi8(lut, hi));
    __m128i sum = _mm_sad_epu8(cnt, _mm_setzero_si128());

    return _mm_cvtsi128_si32(sum) + _mm_extract_epi32(sum, 2);
}

int main(void)
{
    __m128i x  = _mm_set_epi32(123, 41, 93, -2);
    __m128i y  = _mm_set_epi32(1, 2, 3, 4);
    __m256i xy = _mm256_set_m128i(y, x);
    __m256i z  = _mm256_permutevar8x32_epi32(xy, _mm256_castsi128_si256(y));

    return popcnt_si128(_mm256_castsi256_si128(z));
}
