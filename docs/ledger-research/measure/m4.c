// D1558 m4: mmap length rounding (pageRound) and len 0
#define _GNU_SOURCE
#include <stdio.h>
#include <string.h>
#include <errno.h>
#include <sys/mman.h>
static void span(void *p){ FILE *f=fopen("/proc/self/maps","r"); char l[512]; unsigned long a,b;
  while(fgets(l,sizeof l,f)) if(sscanf(l,"%lx-%lx",&a,&b)==2 && a<=(unsigned long)p && (unsigned long)p<b){ printf("  vma %#lx-%#lx len %lu\n",a,b,b-a); break; } fclose(f); }
int main(void){
  size_t lens[]={1,4095,4096,4097,8191};
  for(int i=0;i<5;i++){ char *g=mmap(0,3*4096,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0); munmap(g,3*4096);
    char *p=mmap(g,lens[i],PROT_READ,MAP_PRIVATE|MAP_ANONYMOUS|MAP_FIXED,-1,0); printf("len %zu ->",lens[i]); span(p); }
  errno=0; void *z=mmap(0,0,PROT_READ,MAP_PRIVATE|MAP_ANONYMOUS,-1,0); printf("len0 ret %p errno %d\n",z,errno);
  return 0; }
