// Certificates for one graph on 0, ..., n-1 in its natural order, as explicit words (n <= 7).
// usage: words n maxA seed mask rounds    -> one line per system:  A | w_0 w_1 ... w_{2n-1}
//   A: terminal matching in hexadecimal (encoding of Checker.lean), w_i: word of the start number i.
// The search and the greedy choice are those of ../../Compute/gen/certs.cpp.
#define main certs_main
#include "../../Compute/gen/certs.cpp"
#undef main
int main(int argc,char**argv){
  if(argc<6) return 2;
  n=atoi(argv[1]); size_t maxA=atoi(argv[2]); rng.seed(atoi(argv[3])); int code=strtol(argv[4],0,16);
  VI m(2*n,-1); genM(m,-1,-1); fprintf(stderr,"%zu matchings\n",Ms.size());
  vector<Sys> b; if(!certify(code,atoi(argv[5]),maxA,b)){ fprintf(stderr,"no certificates found\n"); return 1; }
  fprintf(stderr,"%zu systems\n",b.size());
  for(auto&s:b){ for(int i=2*n-1;i>=0;i--) printf("%02x",8*s.A[i]); printf(" |");
    for(auto&w:s.w){ printf(" "); for(int v:w) printf("%d",v); } printf("\n"); }
}
