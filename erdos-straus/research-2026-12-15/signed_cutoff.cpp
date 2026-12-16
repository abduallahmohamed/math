#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdlib>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error Assertions must be enabled
#endif
using namespace std;
using L = long long;
vector<int> primes;
vector<L> divisors(L n, int step = 1) {
  vector<L> ds(1, 1);
  for (L r : primes) {
    if (r * r > n)
      break;
    if (n % r)
      continue;
    int e = 0;
    while (n % r == 0) {
      e++;
      n /= r;
    }
    int s = ds.size();
    for (int i = 0; i < e * step * s; i++)
      ds.push_back(ds[i] * r);
  }
  if (n > 1) {
    int s = ds.size();
    for (int i = 0; i < step * s; i++)
      ds.push_back(ds[i] * n);
  }
  return ds;
}
bool prime(L p) {
  for (L r : primes) {
    if (r * r > p)
      return true;
    if (p % r == 0)
      return false;
  }
  return true;
}
L toughest = 0, bestp = 0, rowa = 0, rowj = 0, rowk = 0, rowh = 0;
bool emit(L p, L a, L j, L k) {
  L f = a + 4 * j;
  if (f <= 0 || k <= 0 || !a || !j || (a & 3) != 3 ||
      4 * abs(a * j) * k != p + f)
    return false;
  auto hs = divisors(abs(a * j) * k, 2);
  for (L h : hs)
    if ((4 * h + 1) % f == 0) {
      L Q = (4 * h + 1) / f;
      L N = (p + f) / 4;
      assert(f < p && f % 4 == 3 && N * N % h == 0 && Q % 4 == 3 &&
             Q * f == 4 * h + 1 && abs(a * j) * k == N);
      L stage = min(min(abs(a), abs(j)), k);
      if (toughest < stage) {
        toughest = stage;
        bestp = p;
        rowa = a;
        rowj = j;
        rowk = k;
        rowh = h;
      }
      return true;
    }
  return false;
}
// Enumerate in order of increasing smallest coordinate (a,j,k).
bool ok(L p) {
  for (int n = 1; 2LL * n * n * n < p; n++) {
    if (n % 2)
      for (L e : {1, -1})
        if ((e * n & 3) == 3) {
          L w = (p + e * n) / 4;
          for (L j : divisors(w))
            for (L d : {1, -1})
              if ((e == 1 || d == 1) && !((w / j + d) % n) &&
                  emit(p, e * n, d * j, (w / j + d) / n))
                return true;
        }
    for (L d : {1, -1}) {
      L w = p + 4 * d * n;
      for (L a : divisors(w))
        for (L e : {1, -1})
          if ((e == 1 || d == 1) && !((w / a + e) % (4 * n)) &&
              emit(p, e * a, d * n, (w / a + e) / (4 * n)))
            return true;
    }
    for (L u : {1, -1}) {
      L w = n * p + u;
      for (L A : divisors(w))
        for (L e : {1, -1}) {
          L d = u * e;
          if ((e == 1 || d == 1) && !((A + d) % n) &&
              !((w / A + e) % (4 * n)) &&
              emit(p, e * ((A + d) / n), d * ((w / A + e) / (4 * n)), n))
            return true;
        }
    }
  }
  return false;
}
int main() {
  vector<bool> sieve(1000000, true);
  for (int i = 2; i < 1000000; i++)
    if (sieve[i]) {
      primes.push_back(i);
      for (int j = i * 2; j < 1000000; j += i)
        sieve[j] = 0;
    }
  L hits = 0;
  for (L p = 73; p < 1000000000; p += 24) {
    // Direct signed rows x=-1, j=1 or 2 cover these classes.
    if (p % 5 == 2 || p % 5 == 3)
      continue;
    if (p % 7 == 3 || p % 7 == 5 || p % 7 == 6)
      continue;
    if (!prime(p))
      continue;
    if (!ok(p)) {
      cerr << "failure " << p << " preceding " << hits << endl;
      return 1;
    }
    ++hits;
  }
  assert(hits == 1587581 && toughest == 29 && bestp == 908472889);
  cout << hits << " filtered primes; maximum minimum coordinate " << toughest
       << " at " << bestp << ", row " << rowa << " " << rowj << " " << rowk
       << " H " << rowh << endl;
}
