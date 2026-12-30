	.file	"t.c"
	.text
	.p2align 4
	.globl	power
	.type	power, @function
power:
.LFB0:
	.cfi_startproc
	endbr64
	movl	$1, %eax
	testq	%rdi, %rdi
	je	.L5
	.p2align 4,,10
	.p2align 3
.L4:
	testb	$1, %dil
	je	.L3
	imulq	%rsi, %rax
.L3:
	imulq	%rsi, %rsi
	sarq	%rdi
	jne	.L4
	ret
	.p2align 4,,10
	.p2align 3
.L5:
	ret
	.cfi_endproc
.LFE0:
	.size	power, .-power
	.p2align 4
	.globl	power5
	.type	power5, @function
power5:
.LFB1:
	.cfi_startproc
	endbr64
	movq	%rdi, %rax
	imulq	%rdi, %rax
	imulq	%rax, %rax
	imulq	%rdi, %rax
	ret
	.cfi_endproc
.LFE1:
	.size	power5, .-power5
	.p2align 4
	.globl	fact
	.type	fact, @function
fact:
.LFB2:
	.cfi_startproc
	endbr64
	movl	$1, %eax
	cmpq	$1, %rdi
	jle	.L15
	.p2align 4,,10
	.p2align 3
.L14:
	movq	%rdi, %rdx
	subq	$1, %rdi
	imulq	%rdx, %rax
	cmpq	$1, %rdi
	jne	.L14
	ret
	.p2align 4,,10
	.p2align 3
.L15:
	ret
	.cfi_endproc
.LFE2:
	.size	fact, .-fact
	.p2align 4
	.globl	fib
	.type	fib, @function
fib:
.LFB3:
	.cfi_startproc
	endbr64
	pushq	%r15
	.cfi_def_cfa_offset 16
	.cfi_offset 15, -16
	movq	%rdi, %r15
	pushq	%r14
	.cfi_def_cfa_offset 24
	.cfi_offset 14, -24
	pushq	%r13
	.cfi_def_cfa_offset 32
	.cfi_offset 13, -32
	pushq	%r12
	.cfi_def_cfa_offset 40
	.cfi_offset 12, -40
	pushq	%rbp
	.cfi_def_cfa_offset 48
	.cfi_offset 6, -48
	pushq	%rbx
	.cfi_def_cfa_offset 56
	.cfi_offset 3, -56
	subq	$200, %rsp
	.cfi_def_cfa_offset 256
	cmpq	$1, %rdi
	jle	.L18
	leaq	-1(%rdi), %rax
	movq	%rdi, %r14
	xorl	%ebx, %ebx
	movq	%rdi, %rbp
	movq	%rax, %rdx
	andq	$-2, %rdx
	subq	%rdx, %r14
	movq	%r14, %r13
.L50:
	movq	%rax, %r12
	cmpq	%r13, %rbp
	je	.L19
	subq	$2, %rbp
	movq	%r12, %rdi
	movq	%rbx, 80(%rsp)
	xorl	%r15d, %r15d
	movq	%rbp, %rax
	movq	%rbp, %rbx
	movq	%r13, %rbp
	andq	$-2, %rax
	subq	%rax, %rdi
	movq	%r12, %rax
	movq	%rdi, 128(%rsp)
.L48:
	movq	128(%rsp), %rdi
	leaq	-1(%rax), %rdx
	movq	%rdx, %r13
	cmpq	%rdi, %rax
	je	.L20
	subq	$2, %rax
	movq	%r13, %rdi
	xorl	%r14d, %r14d
	movq	%rax, %rdx
	movq	%rax, %rcx
	movq	%rbx, %rax
	movq	%r15, %rbx
	andq	$-2, %rdx
	movq	%rax, %r15
	subq	%rdx, %rdi
	movq	%rdi, 120(%rsp)
.L45:
	leaq	-1(%r13), %rdx
	movq	%rdx, %r8
	cmpq	%r13, 120(%rsp)
	je	.L21
	subq	$2, %r13
	movq	%rdx, %rax
	movq	%r14, 88(%rsp)
	xorl	%r12d, %r12d
	movq	%r13, %rsi
	movq	%rbp, 96(%rsp)
	movq	%rcx, %rdi
	movq	%rbx, %rbp
	andq	$-2, %rsi
	movq	%r13, %rbx
	movq	%r15, %r13
	subq	%rsi, %rax
	movq	%rax, 112(%rsp)
.L42:
	leaq	-1(%r8), %rsi
	movq	%rsi, %r10
	cmpq	%r8, 112(%rsp)
	je	.L22
	leaq	-2(%r8), %rsi
	movq	%r10, %r15
	xorl	%r14d, %r14d
	movq	%rdi, %r11
	movq	%rsi, %rcx
	movq	%rsi, 104(%rsp)
	movq	%rbx, %rdx
	movq	%rbp, %rsi
	andq	$-2, %rcx
	subq	%rcx, %r15
	movq	%r12, %rcx
	movq	%r13, %r12
	movq	%r10, %r13
.L39:
	leaq	-1(%r13), %r8
	cmpq	%r13, %r15
	je	.L23
.L82:
	subq	$2, %r13
	movq	%r8, %r10
	xorl	%ebp, %ebp
	movq	%rdx, %rdi
	movq	%r13, %rax
	movq	%r13, 8(%rsp)
	andq	$-2, %rax
	subq	%rax, %r10
	movq	%r10, 32(%rsp)
	movq	%rcx, %r10
	movq	%r8, %rcx
	.p2align 4,,10
	.p2align 3
.L36:
	leaq	-1(%rcx), %rax
	movq	%rax, %rbx
	cmpq	%rcx, 32(%rsp)
	je	.L24
	leaq	-2(%rcx), %r8
	leaq	-4(%rcx), %rdx
	movq	%r8, %rax
	leaq	-5(%rcx), %r9
	leaq	-3(%rcx), %r13
	movq	%rdx, 16(%rsp)
	andq	$-2, %rax
	movq	%rbx, %rcx
	subq	%rax, %rcx
	xorl	%eax, %eax
	movq	%rcx, 64(%rsp)
	movq	%r9, %rcx
	movq	%rax, %r9
	movq	%r13, %rax
.L33:
	movq	64(%rsp), %rdx
	cmpq	%rdx, %rbx
	je	.L25
	movq	%rax, %rdx
	leaq	-4(%rbx), %r13
	movq	%rsi, 40(%rsp)
	movq	%rax, %rsi
	andq	$-2, %rdx
	movq	%r10, 48(%rsp)
	movq	%rdi, %r10
	subq	%rdx, %r13
	movq	16(%rsp), %rdx
	movq	%r12, 56(%rsp)
	movq	%rbx, %r12
	movq	%r13, 24(%rsp)
	leaq	-6(%rbx), %r13
	andq	$-2, %rdx
	movq	$0, (%rsp)
	subq	%rdx, %r13
	movq	%r13, 72(%rsp)
	movq	%rcx, %r13
	leaq	2(%r13), %rdx
	cmpq	%r13, 24(%rsp)
	je	.L26
.L79:
	xorl	%ebx, %ebx
.L27:
	leaq	-1(%rdx), %rdi
	movq	%r8, 184(%rsp)
	movq	%r10, 176(%rsp)
	movq	%r11, 168(%rsp)
	movq	%rsi, 160(%rsp)
	movq	%rcx, 152(%rsp)
	movq	%r9, 144(%rsp)
	movq	%rdx, 136(%rsp)
	call	fib
	movq	136(%rsp), %rdx
	movq	144(%rsp), %r9
	addq	%rax, %rbx
	movq	152(%rsp), %rcx
	movq	160(%rsp), %rsi
	subq	$2, %rdx
	movq	168(%rsp), %r11
	movq	176(%rsp), %r10
	cmpq	$1, %rdx
	movq	184(%rsp), %r8
	jg	.L27
	movq	%r13, %rax
	andl	$1, %eax
	addq	%rbx, %rax
	addq	%rax, (%rsp)
	leaq	-2(%r13), %rax
	cmpq	%rax, 72(%rsp)
	je	.L78
	movq	%rax, %r13
	leaq	2(%r13), %rdx
	cmpq	%r13, 24(%rsp)
	jne	.L79
.L26:
	movq	(%rsp), %r13
	movq	%r12, %rbx
	movq	%rsi, %rax
	movq	%r10, %rdi
	movq	40(%rsp), %rsi
	movq	48(%rsp), %r10
	movq	56(%rsp), %r12
	addq	%r13, %rdx
.L29:
	subq	$2, %rbx
	addq	%rdx, %r9
	subq	$2, %rax
	subq	$2, %rcx
	subq	$2, 16(%rsp)
	cmpq	$1, %rbx
	jne	.L33
	movq	%r9, %rax
	movq	%r8, %rcx
	addq	$1, %rax
	addq	%rax, %rbp
	cmpq	$1, %r8
	jne	.L36
	movq	8(%rsp), %r13
	movq	%r10, %rcx
	movq	%rdi, %rdx
	addq	$1, %rbp
.L83:
	addq	%rbp, %r14
	cmpq	$1, %r13
	jne	.L39
.L81:
	movq	%rsi, %rbp
	movq	104(%rsp), %rsi
	movq	%r12, %r13
	movq	%r11, %rdi
	movq	%rdx, %rbx
	movq	%rcx, %r12
	addq	$1, %r14
.L38:
	movq	%rsi, %r8
	addq	%r14, %r12
	cmpq	$1, %rsi
	jne	.L42
	movq	%r13, %r15
	movq	88(%rsp), %r14
	movq	%rbx, %r13
	movq	%rbp, %rbx
	movq	96(%rsp), %rbp
	movq	%rdi, %rcx
	addq	$1, %r12
.L41:
	addq	%r12, %r14
	cmpq	$1, %r13
	jne	.L45
	movq	%r15, %rdi
	addq	$1, %r14
	movq	%rbx, %r15
	movq	%rcx, %rax
	movq	%rdi, %rbx
	addq	%r14, %r15
	cmpq	$1, %rax
	jne	.L48
.L84:
	movq	%rbp, %r13
	movq	%rbx, %rbp
	movq	80(%rsp), %rbx
	addq	$1, %r15
	addq	%r15, %rbx
	cmpq	$1, %rbp
	jne	.L80
.L68:
	leaq	1(%rbx), %r15
	jmp	.L18
	.p2align 4,,10
	.p2align 3
.L24:
	movq	8(%rsp), %r13
	addq	%rax, %rbp
	movq	%r10, %rcx
	movq	%rdi, %rdx
	addq	%rbp, %r14
	cmpq	$1, %r13
	je	.L81
	leaq	-1(%r13), %r8
	cmpq	%r13, %r15
	jne	.L82
.L23:
	movq	%rsi, %rbp
	movq	%r12, %r13
	movq	104(%rsp), %rsi
	movq	%r11, %rdi
	movq	%rdx, %rbx
	movq	%rcx, %r12
	addq	%r8, %r14
	jmp	.L38
	.p2align 4,,10
	.p2align 3
.L25:
	leaq	-1(%rbx,%r9), %rax
	movq	%r8, %rcx
	addq	%rax, %rbp
	cmpq	$1, %r8
	jne	.L36
	movq	8(%rsp), %r13
	movq	%r10, %rcx
	movq	%rdi, %rdx
	addq	$1, %rbp
	jmp	.L83
.L22:
	movq	%r13, %r15
	movq	88(%rsp), %r14
	movq	%rbx, %r13
	movq	%rdi, %rcx
	movq	%rbp, %rbx
	addq	%rsi, %r12
	movq	96(%rsp), %rbp
	jmp	.L41
	.p2align 4,,10
	.p2align 3
.L78:
	movq	(%rsp), %rdx
	movq	%r12, %rbx
	movq	%rsi, %rax
	movq	%r10, %rdi
	movq	40(%rsp), %rsi
	movq	48(%rsp), %r10
	movq	56(%rsp), %r12
	leaq	1(%rdx,%r13), %rdx
	jmp	.L29
.L21:
	movq	%r15, %rdi
	addq	%rdx, %r14
	movq	%rbx, %r15
	movq	%rcx, %rax
	movq	%rdi, %rbx
	addq	%r14, %r15
	cmpq	$1, %rax
	jne	.L48
	jmp	.L84
.L19:
	leaq	(%rax,%rbx), %r15
.L18:
	addq	$200, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 56
	movq	%r15, %rax
	popq	%rbx
	.cfi_def_cfa_offset 48
	popq	%rbp
	.cfi_def_cfa_offset 40
	popq	%r12
	.cfi_def_cfa_offset 32
	popq	%r13
	.cfi_def_cfa_offset 24
	popq	%r14
	.cfi_def_cfa_offset 16
	popq	%r15
	.cfi_def_cfa_offset 8
	ret
.L20:
	.cfi_restore_state
	movq	%rbp, %r13
	movq	%rbx, %rbp
	movq	80(%rsp), %rbx
	addq	%rdx, %r15
	addq	%r15, %rbx
	cmpq	$1, %rbp
	je	.L68
.L80:
	leaq	-1(%rbp), %rax
	jmp	.L50
	.cfi_endproc
.LFE3:
	.size	fib, .-fib
	.p2align 4
	.globl	gcd
	.type	gcd, @function
gcd:
.LFB4:
	.cfi_startproc
	endbr64
	movq	%rdi, %rax
	movq	%rsi, %rdx
	testq	%rsi, %rsi
	je	.L88
	.p2align 4,,10
	.p2align 3
.L87:
	movq	%rdx, %rcx
	cqto
	idivq	%rcx
	movq	%rcx, %rax
	testq	%rdx, %rdx
	jne	.L87
	movq	%rcx, %rax
	ret
	.p2align 4,,10
	.p2align 3
.L88:
	movq	%rdi, %rcx
	movq	%rcx, %rax
	ret
	.cfi_endproc
.LFE4:
	.size	gcd, .-gcd
	.p2align 4
	.globl	collatz
	.type	collatz, @function
collatz:
.LFB5:
	.cfi_startproc
	endbr64
	xorl	%eax, %eax
	cmpq	$1, %rdi
	jne	.L94
	ret
	.p2align 4,,10
	.p2align 3
.L102:
	leaq	1(%rdi,%rdi,2), %rdi
	addq	$1, %rax
	cmpq	$1, %rdi
	je	.L90
.L103:
	cmpq	$999, %rax
	jg	.L101
.L94:
	testb	$1, %dil
	jne	.L102
	movq	%rdi, %rdx
	addq	$1, %rax
	shrq	$63, %rdx
	addq	%rdx, %rdi
	sarq	%rdi
	cmpq	$1, %rdi
	jne	.L103
.L90:
	ret
	.p2align 4,,10
	.p2align 3
.L101:
	ret
	.cfi_endproc
.LFE5:
	.size	collatz, .-collatz
	.p2align 4
	.globl	look
	.type	look, @function
look:
.LFB6:
	.cfi_startproc
	endbr64
	andl	$7, %edi
	leaq	tab(%rip), %rax
	movslq	(%rax,%rdi,4), %rax
	ret
	.cfi_endproc
.LFE6:
	.size	look, .-look
	.p2align 4
	.globl	sum
	.type	sum, @function
sum:
.LFB7:
	.cfi_startproc
	endbr64
	testq	%rdi, %rdi
	jle	.L108
	movl	$3, %eax
	xorl	%edx, %edx
	leaq	tab(%rip), %rsi
	xorl	%ecx, %ecx
	jmp	.L107
	.p2align 4,,10
	.p2align 3
.L109:
	movq	%rdx, %rax
	andl	$7, %eax
	movslq	(%rsi,%rax,4), %rax
.L107:
	imulq	%rdx, %rax
	addq	$1, %rdx
	addq	%rax, %rcx
	cmpq	%rdx, %rdi
	jne	.L109
	movq	%rcx, %rax
	ret
	.p2align 4,,10
	.p2align 3
.L108:
	xorl	%ecx, %ecx
	movq	%rcx, %rax
	ret
	.cfi_endproc
.LFE7:
	.size	sum, .-sum
	.p2align 4
	.globl	sieve
	.type	sieve, @function
sieve:
.LFB8:
	.cfi_startproc
	endbr64
	movdqa	.LC0(%rip), %xmm0
	movl	$64, %ecx
	cmpq	%rcx, %rdi
	cmovle	%rdi, %rcx
	movaps	%xmm0, -72(%rsp)
	movaps	%xmm0, -56(%rsp)
	movaps	%xmm0, -40(%rsp)
	movaps	%xmm0, -24(%rsp)
	cmpq	$2, %rdi
	jle	.L116
	movl	$2, %edx
	xorl	%edi, %edi
	leaq	-72(%rsp), %rsi
	jmp	.L115
	.p2align 4,,10
	.p2align 3
.L112:
	addq	$1, %rdx
	cmpq	%rdx, %rcx
	jle	.L110
.L115:
	cmpb	$0, (%rsi,%rdx)
	je	.L112
	movq	%rdx, %rax
	addq	$1, %rdi
	imulq	%rdx, %rax
	cmpq	%rax, %rcx
	jle	.L112
	.p2align 4,,10
	.p2align 3
.L114:
	movb	$0, (%rsi,%rax)
	addq	%rdx, %rax
	cmpq	%rax, %rcx
	jg	.L114
	addq	$1, %rdx
	cmpq	%rdx, %rcx
	jg	.L115
.L110:
	movq	%rdi, %rax
	ret
.L116:
	xorl	%edi, %edi
	movq	%rdi, %rax
	ret
	.cfi_endproc
.LFE8:
	.size	sieve, .-sieve
	.p2align 4
	.globl	mix
	.type	mix, @function
mix:
.LFB9:
	.cfi_startproc
	endbr64
	movl	%edi, %ecx
	movq	%rdx, %rax
	movq	%rsi, %r8
	movq	%rdx, %rsi
	andl	$15, %ecx
	movl	%edi, %edx
	andl	$15, %esi
	sarq	%cl, %rax
	addl	$1, %esi
	movq	%rax, %rcx
	movl	%edi, %eax
	imulq	$613566757, %rax, %rax
	shrq	$32, %rax
	subl	%eax, %edx
	shrl	%edx
	addl	%eax, %edx
	movl	%r8d, %eax
	shrl	$2, %edx
	addq	%rdx, %rcx
	cltd
	idivl	%esi
	movq	%rdi, %rax
	shrl	$3, %edi
	movslq	%edx, %rdx
	addq	%rdx, %rcx
	imulq	%r8
	sall	$5, %r8d
	xorl	%r8d, %edi
	leaq	(%rcx,%rdx), %rax
	orq	%rdi, %rax
	ret
	.cfi_endproc
.LFE9:
	.size	mix, .-mix
	.p2align 4
	.globl	slen
	.type	slen, @function
slen:
.LFB10:
	.cfi_startproc
	endbr64
	cmpb	$0, (%rdi)
	je	.L122
	subq	$8, %rsp
	.cfi_def_cfa_offset 16
	addq	$1, %rdi
	call	strlen@PLT
	addq	$8, %rsp
	.cfi_def_cfa_offset 8
	addq	$1, %rax
	ret
	.p2align 4,,10
	.p2align 3
.L122:
	xorl	%eax, %eax
	ret
	.cfi_endproc
.LFE10:
	.size	slen, .-slen
	.p2align 4
	.globl	hello
	.type	hello, @function
hello:
.LFB11:
	.cfi_startproc
	endbr64
	movl	$12, %eax
	ret
	.cfi_endproc
.LFE11:
	.size	hello, .-hello
	.p2align 4
	.globl	bits
	.type	bits, @function
bits:
.LFB12:
	.cfi_startproc
	endbr64
	xorl	%edx, %edx
	testq	%rdi, %rdi
	je	.L128
	.p2align 4,,10
	.p2align 3
.L130:
	leaq	-1(%rdi), %rax
	addq	$1, %rdx
	andq	%rax, %rdi
	jne	.L130
.L128:
	movq	%rdx, %rax
	ret
	.cfi_endproc
.LFE12:
	.size	bits, .-bits
	.p2align 4
	.globl	isqrt
	.type	isqrt, @function
isqrt:
.LFB13:
	.cfi_startproc
	endbr64
	xorl	%eax, %eax
	.p2align 4,,10
	.p2align 3
.L134:
	movl	%eax, %ecx
	addl	$1, %eax
	movl	%eax, %edx
	imull	%eax, %edx
	cmpl	%edi, %edx
	jle	.L134
	movl	%ecx, %eax
	ret
	.cfi_endproc
.LFE13:
	.size	isqrt, .-isqrt
	.section	.rodata
	.align 32
	.type	tab, @object
	.size	tab, 32
tab:
	.long	3
	.long	1
	.long	4
	.long	1
	.long	5
	.long	9
	.long	-2
	.long	6
	.section	.rodata.cst16,"aM",@progbits,16
	.align 16
.LC0:
	.byte	1
	.byte	1
	.byte	1
	.byte	1
	.byte	1
	.byte	1
	.byte	1
	.byte	1
	.byte	1
	.byte	1
	.byte	1
	.byte	1
	.byte	1
	.byte	1
	.byte	1
	.byte	1
	.ident	"GCC: (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0"
	.section	.note.GNU-stack,"",@progbits
	.section	.note.gnu.property,"a"
	.align 8
	.long	1f - 0f
	.long	4f - 1f
	.long	5
0:
	.string	"GNU"
1:
	.align 8
	.long	0xc0000002
	.long	3f - 2f
2:
	.long	0x3
3:
	.align 8
4:
