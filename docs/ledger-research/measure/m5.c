/* m5: getauxval for types absent from the auxv (auxvDefault), static and dynamic glibc 2.39 on GB10. */
#include <stdio.h>
#include <errno.h>
#include <sys/auxv.h>
#include <gnu/libc-version.h>
int main(void){
  unsigned long absent[]={1,2,10,18,19,20,21,22,24,30,32,40,47,50,52,60,99,1000,0xffffffffUL};
  int n=sizeof absent/sizeof *absent, bad=0;
  printf("glibc %s\n", gnu_get_libc_version());
  for(int i=0;i<n;i++){ errno=0; unsigned long v=getauxval(absent[i]); int e=errno;
    printf("getauxval(%lu)=%lu errno=%d\n", absent[i], v, e); if(v) bad++; }
  errno=0; unsigned long pg=getauxval(6); printf("control getauxval(6)=%lu errno=%d\n", pg, errno);
  printf("absent-nonzero=%d\n", bad); return 0; }
