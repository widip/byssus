	.file	"t.c"
	.text
	.globl	power
	.type	power, @function
power:
.LFB0:
	.cfi_startproc
	endbr64
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register 6
	movq	%rdi, -24(%rbp)
	movq	%rsi, -32(%rbp)
	movq	$1, -8(%rbp)
	jmp	.L2
.L4:
	movq	-24(%rbp), %rax
	andl	$1, %eax
	testq	%rax, %rax
	je	.L3
	movq	-8(%rbp), %rax
	imulq	-32(%rbp), %rax
	movq	%rax, -8(%rbp)
.L3:
	movq	-32(%rbp), %rax
	imulq	%rax, %rax
	movq	%rax, -32(%rbp)
	sarq	-24(%rbp)
.L2:
	cmpq	$0, -24(%rbp)
	jne	.L4
	movq	-8(%rbp), %rax
	popq	%rbp
	.cfi_def_cfa 7, 8
	ret
	.cfi_endproc
.LFE0:
	.size	power, .-power
	.globl	power5
	.type	power5, @function
power5:
.LFB1:
	.cfi_startproc
	endbr64
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register 6
	movq	%rdi, -8(%rbp)
	movq	-8(%rbp), %rax
	imulq	%rax, %rax
	imulq	-8(%rbp), %rax
	imulq	-8(%rbp), %rax
	imulq	-8(%rbp), %rax
	popq	%rbp
	.cfi_def_cfa 7, 8
	ret
	.cfi_endproc
.LFE1:
	.size	power5, .-power5
	.globl	fact
	.type	fact, @function
fact:
.LFB2:
	.cfi_startproc
	endbr64
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register 6
	subq	$16, %rsp
	movq	%rdi, -8(%rbp)
	cmpq	$1, -8(%rbp)
	jle	.L9
	movq	-8(%rbp), %rax
	subq	$1, %rax
	movq	%rax, %rdi
	call	fact
	imulq	-8(%rbp), %rax
	jmp	.L11
.L9:
	movl	$1, %eax
.L11:
	leave
	.cfi_def_cfa 7, 8
	ret
	.cfi_endproc
.LFE2:
	.size	fact, .-fact
	.globl	fib
	.type	fib, @function
fib:
.LFB3:
	.cfi_startproc
	endbr64
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register 6
	pushq	%rbx
	subq	$24, %rsp
	.cfi_offset 3, -24
	movq	%rdi, -24(%rbp)
	cmpq	$1, -24(%rbp)
	jle	.L13
	movq	-24(%rbp), %rax
	subq	$1, %rax
	movq	%rax, %rdi
	call	fib
	movq	%rax, %rbx
	movq	-24(%rbp), %rax
	subq	$2, %rax
	movq	%rax, %rdi
	call	fib
	addq	%rbx, %rax
	jmp	.L15
.L13:
	movq	-24(%rbp), %rax
.L15:
	movq	-8(%rbp), %rbx
	leave
	.cfi_def_cfa 7, 8
	ret
	.cfi_endproc
.LFE3:
	.size	fib, .-fib
	.globl	gcd
	.type	gcd, @function
gcd:
.LFB4:
	.cfi_startproc
	endbr64
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register 6
	movq	%rdi, -24(%rbp)
	movq	%rsi, -32(%rbp)
	jmp	.L17
.L18:
	movq	-24(%rbp), %rax
	cqto
	idivq	-32(%rbp)
	movq	%rdx, -8(%rbp)
	movq	-32(%rbp), %rax
	movq	%rax, -24(%rbp)
	movq	-8(%rbp), %rax
	movq	%rax, -32(%rbp)
.L17:
	cmpq	$0, -32(%rbp)
	jne	.L18
	movq	-24(%rbp), %rax
	popq	%rbp
	.cfi_def_cfa 7, 8
	ret
	.cfi_endproc
.LFE4:
	.size	gcd, .-gcd
	.globl	collatz
	.type	collatz, @function
collatz:
.LFB5:
	.cfi_startproc
	endbr64
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register 6
	movq	%rdi, -24(%rbp)
	movq	$0, -8(%rbp)
	jmp	.L21
.L25:
	movq	-24(%rbp), %rax
	andl	$1, %eax
	testq	%rax, %rax
	je	.L22
	movq	-24(%rbp), %rdx
	movq	%rdx, %rax
	addq	%rax, %rax
	addq	%rdx, %rax
	addq	$1, %rax
	jmp	.L23
.L22:
	movq	-24(%rbp), %rax
	movq	%rax, %rdx
	shrq	$63, %rdx
	addq	%rdx, %rax
	sarq	%rax
.L23:
	movq	%rax, -24(%rbp)
	addq	$1, -8(%rbp)
.L21:
	cmpq	$1, -24(%rbp)
	je	.L24
	cmpq	$999, -8(%rbp)
	jle	.L25
.L24:
	movq	-8(%rbp), %rax
	popq	%rbp
	.cfi_def_cfa 7, 8
	ret
	.cfi_endproc
.LFE5:
	.size	collatz, .-collatz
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
	.text
	.globl	look
	.type	look, @function
look:
.LFB6:
	.cfi_startproc
	endbr64
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register 6
	movq	%rdi, -8(%rbp)
	movq	-8(%rbp), %rax
	andl	$7, %eax
	leaq	0(,%rax,4), %rdx
	leaq	tab(%rip), %rax
	movl	(%rdx,%rax), %eax
	cltq
	popq	%rbp
	.cfi_def_cfa 7, 8
	ret
	.cfi_endproc
.LFE6:
	.size	look, .-look
	.globl	sum
	.type	sum, @function
sum:
.LFB7:
	.cfi_startproc
	endbr64
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register 6
	movq	%rdi, -24(%rbp)
	movq	$0, -8(%rbp)
	movq	$0, -16(%rbp)
	jmp	.L30
.L31:
	movq	-16(%rbp), %rax
	andl	$7, %eax
	leaq	0(,%rax,4), %rdx
	leaq	tab(%rip), %rax
	movl	(%rdx,%rax), %eax
	cltq
	imulq	-16(%rbp), %rax
	addq	%rax, -8(%rbp)
	addq	$1, -16(%rbp)
.L30:
	movq	-16(%rbp), %rax
	cmpq	-24(%rbp), %rax
	jl	.L31
	movq	-8(%rbp), %rax
	popq	%rbp
	.cfi_def_cfa 7, 8
	ret
	.cfi_endproc
.LFE7:
	.size	sum, .-sum
	.globl	sieve
	.type	sieve, @function
sieve:
.LFB8:
	.cfi_startproc
	endbr64
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register 6
	movq	%rdi, -104(%rbp)
	movl	$0, -4(%rbp)
	jmp	.L34
.L35:
	movl	-4(%rbp), %eax
	cltq
	movb	$1, -96(%rbp,%rax)
	addl	$1, -4(%rbp)
.L34:
	cmpl	$63, -4(%rbp)
	jle	.L35
	movq	$0, -16(%rbp)
	cmpq	$64, -104(%rbp)
	jle	.L36
	movq	$64, -104(%rbp)
.L36:
	movq	$2, -24(%rbp)
	jmp	.L37
.L41:
	leaq	-96(%rbp), %rdx
	movq	-24(%rbp), %rax
	addq	%rdx, %rax
	movzbl	(%rax), %eax
	testb	%al, %al
	je	.L38
	addq	$1, -16(%rbp)
	movq	-24(%rbp), %rax
	imulq	%rax, %rax
	movq	%rax, -32(%rbp)
	jmp	.L39
.L40:
	leaq	-96(%rbp), %rdx
	movq	-32(%rbp), %rax
	addq	%rdx, %rax
	movb	$0, (%rax)
	movq	-24(%rbp), %rax
	addq	%rax, -32(%rbp)
.L39:
	movq	-32(%rbp), %rax
	cmpq	-104(%rbp), %rax
	jl	.L40
.L38:
	addq	$1, -24(%rbp)
.L37:
	movq	-24(%rbp), %rax
	cmpq	-104(%rbp), %rax
	jl	.L41
	movq	-16(%rbp), %rax
	popq	%rbp
	.cfi_def_cfa 7, 8
	ret
	.cfi_endproc
.LFE8:
	.size	sieve, .-sieve
	.globl	mix
	.type	mix, @function
mix:
.LFB9:
	.cfi_startproc
	endbr64
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register 6
	pushq	%rbx
	.cfi_offset 3, -24
	movq	%rdi, -40(%rbp)
	movq	%rsi, -48(%rbp)
	movq	%rdx, -56(%rbp)
	movq	-40(%rbp), %rax
	movl	%eax, -20(%rbp)
	movq	-48(%rbp), %rax
	movl	%eax, -24(%rbp)
	movl	-20(%rbp), %eax
	shrl	$3, %eax
	movl	%eax, %edx
	movl	-24(%rbp), %eax
	sall	$5, %eax
	xorl	%edx, %eax
	movl	%eax, %r8d
	movq	-40(%rbp), %rax
	andl	$15, %eax
	movq	-56(%rbp), %rdx
	movl	%eax, %ecx
	sarq	%cl, %rdx
	movq	%rdx, %rcx
	movl	-20(%rbp), %edx
	movl	%edx, %eax
	imulq	$613566757, %rax, %rax
	shrq	$32, %rax
	subl	%eax, %edx
	shrl	%edx
	addl	%edx, %eax
	shrl	$2, %eax
	movl	%eax, %eax
	addq	%rax, %rcx
	movq	-56(%rbp), %rax
	andl	$15, %eax
	addl	$1, %eax
	movl	%eax, %esi
	movl	-24(%rbp), %eax
	cltd
	idivl	%esi
	movl	%edx, %eax
	cltq
	addq	%rcx, %rax
	movq	%rax, %r9
	movq	-40(%rbp), %rax
	movq	%rax, %rcx
	movq	%rax, %rbx
	sarq	$63, %rbx
	movq	-48(%rbp), %rax
	cqto
	movq	%rbx, %rdi
	imulq	%rax, %rdi
	movq	%rdx, %rsi
	imulq	%rcx, %rsi
	addq	%rdi, %rsi
	mulq	%rcx
	leaq	(%rsi,%rdx), %rcx
	movq	%rcx, %rdx
	movq	%rdx, %rax
	movq	%rax, %rdx
	sarq	$63, %rdx
	addq	%r9, %rax
	orq	%r8, %rax
	movq	-8(%rbp), %rbx
	leave
	.cfi_def_cfa 7, 8
	ret
	.cfi_endproc
.LFE9:
	.size	mix, .-mix
	.globl	slen
	.type	slen, @function
slen:
.LFB10:
	.cfi_startproc
	endbr64
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register 6
	movq	%rdi, -24(%rbp)
	movq	$0, -8(%rbp)
	jmp	.L46
.L47:
	addq	$1, -8(%rbp)
.L46:
	movq	-24(%rbp), %rdx
	movq	-8(%rbp), %rax
	addq	%rdx, %rax
	movzbl	(%rax), %eax
	testb	%al, %al
	jne	.L47
	movq	-8(%rbp), %rax
	popq	%rbp
	.cfi_def_cfa 7, 8
	ret
	.cfi_endproc
.LFE10:
	.size	slen, .-slen
	.section	.rodata
.LC0:
	.string	"hello, world"
	.text
	.globl	hello
	.type	hello, @function
hello:
.LFB11:
	.cfi_startproc
	endbr64
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register 6
	leaq	.LC0(%rip), %rax
	movq	%rax, %rdi
	call	slen
	popq	%rbp
	.cfi_def_cfa 7, 8
	ret
	.cfi_endproc
.LFE11:
	.size	hello, .-hello
	.globl	bits
	.type	bits, @function
bits:
.LFB12:
	.cfi_startproc
	endbr64
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register 6
	movq	%rdi, -24(%rbp)
	movq	$0, -8(%rbp)
	jmp	.L52
.L53:
	movq	-24(%rbp), %rax
	subq	$1, %rax
	andq	%rax, -24(%rbp)
	addq	$1, -8(%rbp)
.L52:
	cmpq	$0, -24(%rbp)
	jne	.L53
	movq	-8(%rbp), %rax
	popq	%rbp
	.cfi_def_cfa 7, 8
	ret
	.cfi_endproc
.LFE12:
	.size	bits, .-bits
	.globl	isqrt
	.type	isqrt, @function
isqrt:
.LFB13:
	.cfi_startproc
	endbr64
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register 6
	movl	%edi, -20(%rbp)
	movl	$0, -4(%rbp)
	jmp	.L56
.L57:
	addl	$1, -4(%rbp)
.L56:
	movl	-4(%rbp), %eax
	leal	1(%rax), %edx
	movl	-4(%rbp), %eax
	addl	$1, %eax
	imull	%edx, %eax
	cmpl	%eax, -20(%rbp)
	jge	.L57
	movl	-4(%rbp), %eax
	popq	%rbp
	.cfi_def_cfa 7, 8
	ret
	.cfi_endproc
.LFE13:
	.size	isqrt, .-isqrt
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
