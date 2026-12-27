void require_equal(const char *left,const char *right) {
    FILE *a=open_file(left,"rb"), *b=open_file(right,"rb");
    unsigned char x[8192],y[8192];
    int ok=1;
    for (;;) {
        size_t n=fread(x,1,sizeof x,a);
        size_t m=fread(y,1,sizeof y,b);
        if (n!=m || memcmp(x,y,n)) { ok=0; break; }
        if (n<sizeof x) {
            if (!feof(a) || !feof(b)) ok=0;
            break;
        }
    }
    if (ferror(a) || ferror(b)) ok=0;
    if (fclose(a)) ok=0;
    if (fclose(b)) ok=0;
    if (!ok) reject("files differ or I/O failed: %s and %s",left,right);
}

void copy_file(const char *left,const char *right) {
    FILE *a=open_file(left,"rb"), *b=open_file(right,"wbx");
    unsigned char x[8192];
    int ok=1;
    for (;;) {
        size_t n=fread(x,1,sizeof x,a);
        if (n && fwrite(x,1,n,b)!=n) { ok=0; break; }
        if (n<sizeof x) {
            if (!feof(a)) ok=0;
            break;
        }
    }
    if (ferror(a) || ferror(b)) ok=0;
    if (fclose(a)) ok=0;
    if (fclose(b)) ok=0;
    if (!ok) reject("copy failed: %s to %s",left,right);
}
