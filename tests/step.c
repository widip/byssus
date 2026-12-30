// Runs a program one instruction at a time, and prints its registers before each one: 16, and the counter.
#include <stdio.h>
#include <sys/ptrace.h>
#include <sys/user.h>
#include <sys/wait.h>
#include <unistd.h>

int main(int argc, char **argv) {
    int status;
    pid_t child = fork();
    if (child == 0) {
        dup2(2, 1);                        // what the program prints goes to stderr
        ptrace(PTRACE_TRACEME, 0, 0, 0);
        execl(argv[1], argv[1], (char *)0);
        _exit(127);
    }
    while (waitpid(child, &status, 0) > 0 && WIFSTOPPED(status)) {
        struct user_regs_struct r;
        ptrace(PTRACE_GETREGS, child, 0, &r);
        long long v[] = {r.rax, r.rbx, r.rcx, r.rdx, r.rsi, r.rdi, r.rbp, r.rsp,
                         r.r8, r.r9, r.r10, r.r11, r.r12, r.r13, r.r14, r.r15, r.rip};
        for (int i = 0; i < 17; i++)
            printf("%lld ", v[i]);
        printf("\n");
        ptrace(PTRACE_SINGLESTEP, child, 0, 0);
    }
    printf("exit %d\n", WEXITSTATUS(status));
    return 0;
}
