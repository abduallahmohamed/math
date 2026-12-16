#include <stdio.h>
#include <assert.h>
#include <string.h>
// Enumerate nondecreasing lists with repetition. A is the set of all
// subset products of the prefix, including 1. A missed target and its
// complement must stay absent at every prefix.
static int R, n, U[80], seq[40], best[40][40], avoid[200];
static long long freq[40], complete[40], actual[40];
static int audit_depth, labelled;
static void inspect(int d,const int *A,int m) {
  // This runs on maximal unpaired profiles from the two-target calculation.
  int has13=0,J=0;
  for(int j=0;j<d;j++)if(seq[j]==13)has13++;
  assert(has13==1 || (R==13 && has13==3));
  for(int x=1;x<200;x+=2)if(x*x%25*x%25*x%25==1){
    int safe=1;
    for(int j=0;j<m;j++)if(avoid[x*A[j]%200])safe=0;
    assert(safe==(x==1));
  }
  for(int j=0;j<m;j++){
    int y=A[j];
    if(y==23 || 3*y%200==23 || 13*y%200==23 || 39*y%200==23)J=1;
  }
  labelled+=J;
}
static void dfs(int d,int lo,int *A,int m,int P){
  assert(d<39);
  if(d==audit_depth)inspect(d,A,m);
  if(P*P%25*P%25*P%25==R*R%25*R%25*R%25)complete[d]++;
  if(P==R)actual[d]++;
  if(!freq[d]++) for(int i=0;i<d;i++)best[d][i]=seq[i];
  for(int i=lo;i<n;i++){
    int x=U[i], ok=1, B[80], h[200]={0}, k=m;
    for(int j=0;j<m;j++) if(avoid[A[j]*x%200]){ok=0;break;}
    if(!ok)continue;
    seq[d]=x;
    for(int j=0;j<m;j++){B[j]=A[j];h[A[j]]=1;}
    for(int j=0;j<m;j++)if(!h[x*A[j]%200])B[k++]=x*A[j]%200;
    assert(k>m && k<=80);
    dfs(d+1,i,B,k,P*x%200);
  }
}
int main(int argc,char **argv){
 int third=argc==2 && strcmp(argv[1],"third")==0;
 assert(argc==1 || third);
 int small[]={1,3,13,39},targets[]={173,199,23},one[]={1};
 for(int even=0;even<2-third;even++)for(R=13;R<=93;R+=40){
   n=0;
   for(int x=1;x<200;x+=2)if(x%5){
     avoid[x]=0;
     for(int i=0;i<4;i++)for(int j=0;j<2+third;j++){
       int a=small[i],t=targets[j];
       if(a*x%200==t || t*x%200==a*R%200)avoid[x]=1;
     }
     if((!even || x%5==1 || x%5==4) && !avoid[x] && x*x%25*x%25*x%25!=1)U[n++]=x;
   }
   audit_depth=(!third && !even)?9+(R-13)/10:-1;
   labelled=0;
   dfs(0,0,one,1,1);
   int limit=(even?6:10)+(R-13)/(even?20:10);
   if(third && R!=13)limit-=2;
   if(audit_depth>0){
      assert(labelled==(R==13?99:R==53?44:60));
      fprintf(stderr,"R=%d maximal lists %lld, target 23 present %d\n",R,freq[audit_depth],labelled);
   }
   assert(freq[limit-1] && !freq[limit]);
   if(!even)assert(actual[limit-1]);
   printf("R=%d mode=%s cutoff=%d\n",R,third?"third":even?"blocks":"single",limit);
   for(int i=0;freq[i];i++){
      printf("%d %lld %lld %lld",i,freq[i],complete[i],actual[i]);
      freq[i]=complete[i]=actual[i]=0;
      for(int j=0;j<i;j++)printf(" %d",best[i][j]);
      puts("");
   }
   fflush(stdout);
 }
}
