	.file	"t.c"
	.text
	.globl	power
	.type	power, @function
power:
.LFB0:
	.cfi_startproc
	endbr64
	testq	%rdi, %rdi
	je	.L5
	movl	$1, %eax
	jmp	.L4
.L3:
	imulq	%rsi, %rsi
	sarq	%rdi
	je	.L7
.L4:
	testb	$1, %dil
	je	.L3
	imulq	%rsi, %rax
	jmp	.L3
.L7:
	ret
.L5:
	movl	$1, %eax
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
	movq	%rdi, %rax
	imulq	%rdi, %rax
	imulq	%rax, %rax
	imulq	%rdi, %rax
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
	movl	$1, %eax
	cmpq	$1, %rdi
	jg	.L16
	ret
.L16:
	pushq	%rbx
	.cfi_def_cfa_offset 16
	.cfi_offset 3, -16
	movq	%rdi, %rbx
	leaq	-1(%rdi), %rdi
	call	fact
	imulq	%rbx, %rax
	popq	%rbx
	.cfi_def_cfa_offset 8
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
	pushq	%rbx
	.cfi_def_cfa_offset 24
	.cfi_offset 3, -24
	subq	$8, %rsp
	.cfi_def_cfa_offset 32
	movq	%rdi, %rbx
	cmpq	$1, %rdi
	jg	.L20
.L18:
	movq	%rbx, %rax
	addq	$8, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 24
	popq	%rbx
	.cfi_def_cfa_offset 16
	popq	%rbp
	.cfi_def_cfa_offset 8
	ret
.L20:
	.cfi_restore_state
	leaq	-1(%rdi), %rdi
	call	fib
	movq	%rax, %rbp
	leaq	-2(%rbx), %rdi
	call	fib
	leaq	0(%rbp,%rax), %rbx
	jmp	.L18
	.cfi_endproc
.LFE3:
	.size	fib, .-fib
	.globl	gcd
	.type	gcd, @function
gcd:
.LFB4:
	.cfi_startproc
	endbr64
	movq	%rdi, %rax
	testq	%rsi, %rsi
	je	.L24
.L23:
	movq	%rsi, %rcx
	cqto
	idivq	%rsi
	movq	%rdx, %rsi
	movq	%rcx, %rax
	testq	%rdx, %rdx
	jne	.L23
.L21:
	movq	%rcx, %rax
	ret
.L24:
	movq	%rdi, %rcx
	jmp	.L21
	.cfi_endproc
.LFE4:
	.size	gcd, .-gcd
	.globl	collatz
	.type	collatz, @function
collatz:
.LFB5:
	.cfi_startproc
	endbr64
	cmpq	$1, %rdi
	je	.L32
	movl	$0, %eax
	jmp	.L30
.L28:
	movq	%rdi, %rdx
	shrq	$63, %rdx
	addq	%rdx, %rdi
	sarq	%rdi
.L29:
	addq	$1, %rax
	cmpq	$1, %rdi
	je	.L26
	cmpq	$999, %rax
	jg	.L34
.L30:
	testb	$1, %dil
	je	.L28
	leaq	1(%rdi,%rdi,2), %rdi
	jmp	.L29
.L34:
	ret
.L32:
	movl	$0, %eax
.L26:
	ret
	.cfi_endproc
.LFE5:
	.size	collatz, .-collatz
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
	.globl	sum
	.type	sum, @function
sum:
.LFB7:
	.cfi_startproc
	endbr64
	testq	%rdi, %rdi
	jle	.L39
	movl	$0, %eax
	movl	$0, %ecx
	leaq	tab(%rip), %rsi
.L38:
	movq	%rax, %rdx
	andl	$7, %edx
	movslq	(%rsi,%rdx,4), %rdx
	imulq	%rax, %rdx
	addq	%rdx, %rcx
	addq	$1, %rax
	cmpq	%rax, %rdi
	jne	.L38
.L36:
	movq	%rcx, %rax
	ret
.L39:
	movl	$0, %ecx
	jmp	.L36
	.cfi_endproc
.LFE7:
	.size	sum, .-sum
	.globl	sieve
	.type	sieve, @function
sieve:
.LFB8:
	.cfi_startproc
	endbr64
	leaq	-72(%rsp), %rax
	leaq	-8(%rsp), %rdx
.L42:
	movb	$1, (%rax)
	addq	$1, %rax
	cmpq	%rdx, %rax
	jne	.L42
	movl	$64, %ecx
	cmpq	%rcx, %rdi
	cmovle	%rdi, %rcx
	cmpq	$2, %rdi
	jle	.L47
	movl	$2, %edx
	movl	$0, %edi
	leaq	-72(%rsp), %rsi
	jmp	.L46
.L45:
	movb	$0, (%rax,%rsi)
	addq	%rdx, %rax
	cmpq	%rax, %rcx
	jg	.L45
.L44:
	addq	$1, %rdx
	cmpq	%rdx, %rcx
	jle	.L41
.L46:
	cmpb	$0, (%rdx,%rsi)
	je	.L44
	addq	$1, %rdi
	movq	%rdx, %rax
	imulq	%rdx, %rax
	cmpq	%rax, %rcx
	jg	.L45
	jmp	.L44
.L47:
	movl	$0, %edi
.L41:
	movq	%rdi, %rax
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
	movq	%rdx, %r8
	movl	%edi, %ecx
	andl	$15, %ecx
	movq	%rdx, %rax
	sarq	%cl, %rax
	movq	%rax, %rcx
	movl	%edi, %edx
	imulq	$613566757, %rdx, %rdx
	shrq	$32, %rdx
	movl	%edi, %eax
	subl	%edx, %eax
	shrl	%eax
	addl	%edx, %eax
	shrl	$2, %eax
	movl	%eax, %eax
	addq	%rax, %rcx
	andl	$15, %r8d
	addl	$1, %r8d
	movl	%esi, %eax
	cltd
	idivl	%r8d
	movslq	%edx, %rdx
	addq	%rdx, %rcx
	movq	%rdi, %r9
	sarq	$63, %r9
	movq	%rsi, %rax
	cqto
	movq	%r9, %r8
	imulq	%rsi, %r8
	movq	%rdx, %rax
	imulq	%rdi, %rax
	addq	%rax, %r8
	movq	%rdi, %rax
	mulq	%rsi
	addq	%rdx, %r8
	leaq	(%rcx,%r8), %rax
	shrl	$3, %edi
	sall	$5, %esi
	xorl	%esi, %edi
	orq	%rdi, %rax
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
	cmpb	$0, (%rdi)
	je	.L55
	movl	$0, %eax
.L54:
	addq	$1, %rax
	cmpb	$0, (%rdi,%rax)
	jne	.L54
	ret
.L55:
	movl	$0, %eax
	ret
	.cfi_endproc
.LFE10:
	.size	slen, .-slen
	.section	.rodata.str1.1,"aMS",@progbits,1
.LC0:
	.string	"hello, world"
	.text
	.globl	hello
	.type	hello, @function
hello:
.LFB11:
	.cfi_startproc
	endbr64
	leaq	.LC0(%rip), %rdi
	call	slen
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
	testq	%rdi, %rdi
	je	.L61
	movl	$0, %edx
.L60:
	leaq	-1(%rdi), %rax
	addq	$1, %rdx
	andq	%rax, %rdi
	jne	.L60
.L58:
	movq	%rdx, %rax
	ret
.L61:
	movl	$0, %edx
	jmp	.L58
	.cfi_endproc
.LFE12:
	.size	bits, .-bits
	.globl	isqrt
	.type	isqrt, @function
isqrt:
.LFB13:
	.cfi_startproc
	endbr64
	movl	$0, %eax
.L64:
	movl	%eax, %ecx
	addl	$1, %eax
	movl	%eax, %edx
	imull	%eax, %edx
	cmpl	%edi, %edx
	jle	.L64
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
