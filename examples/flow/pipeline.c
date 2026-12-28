extern void read_part(void);
extern void compare(void);
extern void publish(void);
extern void log_status(void);
extern _Noreturn void reject(void);

void pipeline(unsigned count,int retry,int error) {
    if (error) reject();
    while (count) {
        read_part();
        --count;
        if (retry) continue;
        log_status();
    }
    if (retry) {
        compare();
        compare();
    } else {
        compare();
        log_status();
        compare();
    }
    publish();
}
