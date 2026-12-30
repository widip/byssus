#include "rapidhash.h"
// rapidhash with the length first, so that it can be fixed.
uint64_t rapid(size_t len, const void *key, uint64_t seed) { return rapidhash_withSeed(key, len, seed); }
uint64_t micro(size_t len, const void *key, uint64_t seed) { return rapidhashMicro_withSeed(key, len, seed); }
uint64_t nano(size_t len, const void *key, uint64_t seed) { return rapidhashNano_withSeed(key, len, seed); }
// rapidhash(key, len), with the default seed.
uint64_t hash(size_t len, const void *key) { return rapidhash(key, len); }
