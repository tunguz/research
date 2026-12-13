/*
 * Check Lake artifact filenames on little-endian hosts. The local cache
 * verifier uses the same two hash steps as the AxiomMath cache helper
 * https://cfsg-downloads.axiommath.workers.dev/lake/lake-cache-get-fast.sh
 * (Apache-2.0), implemented here in C for large batches.
 */
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include <fcntl.h>
#include <sys/stat.h>
#include <sys/mman.h>
#include <unistd.h>

static uint64_t lake_hash(const unsigned char *p, size_t n) {
    const uint64_t m = UINT64_C(0xc6a4a7935bd1e995);
    uint64_t h = 11 ^ (n * m);
    while (n >= 8) {
        uint64_t k;
        memcpy(&k, p, 8);
        k *= m;
        k ^= k >> 47;
        h = (h ^ (k * m)) * m;
        p += 8;
        n -= 8;
    }
    if (n) {
        uint64_t tail = 0;
        memcpy(&tail, p, n);
        h = (h ^ tail) * m;
    }
    h = (h ^ (h >> 47)) * m;
    h = (h ^ (h >> 47)) * m;
    h ^= h >> 47;
    return (1723 ^ h ^ m) * m;
}

int main(void) {
    const uint16_t little = 1;
    if (!*(const unsigned char *)&little) return 2;
    char path[8192], expected[32];
    while (fgets(path, sizeof(path), stdin)) {
        path[strcspn(path, "\n")] = '\0';
        const char *base = strrchr(path, '/');
        base = base ? base + 1 : path;
        struct stat st;
        int fd = open(path, O_RDONLY);
        if (fd == -1) { puts(path); continue; }
        if (fstat(fd, &st) || st.st_size <= 0) {
            close(fd); puts(path); continue;
        }
        size_t n = (size_t)st.st_size;
        void *buf = mmap(NULL, n, PROT_READ, MAP_PRIVATE, fd, 0);
        close(fd);
        if (buf == MAP_FAILED) { puts(path); continue; }
        snprintf(expected, sizeof(expected), "%016" PRIx64 ".ltar", lake_hash(buf, n));
        munmap(buf, n);
        if (strcmp(base, expected)) puts(path);
    }
    return ferror(stdin) || ferror(stdout);
}
