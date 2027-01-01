	.file	"loops.c"
	.text
	.p2align 4
	.globl	sum
	.type	sum, @function
sum:
	testq	%rsi, %rsi
	je	.L4
	xorl	%eax, %eax
	xorl	%edx, %edx
	.p2align 4,,10
	.p2align 3
.L3:
	addq	(%rdi,%rax,8), %rdx
	addq	$1, %rax
	cmpq	%rsi, %rax
	jne	.L3
	movq	%rdx, %rax
	ret
	.p2align 4,,10
	.p2align 3
.L4:
	xorl	%edx, %edx
	movq	%rdx, %rax
	ret
	.size	sum, .-sum
	.p2align 4
	.globl	lanes
	.type	lanes, @function
lanes:
	pushq	%r15
	movq	%rdi, %rcx
	movq	%rsi, %r10
	movl	$5, %edi
	pushq	%r14
	movl	$4, %r8d
	movl	$2, %esi
	movl	$3, %r11d
	movl	$1, %r9d
	.p2align 4,,10
	.p2align 3
.L8:
	movq	(%rcx), %rax
	addq	$80, %rcx
	xorq	%r9, %rax
	mulq	-72(%rcx)
	xorq	%rax, %rdx
	movq	-64(%rcx), %rax
	movq	%rdx, %r9
	xorq	%rsi, %rax
	mulq	-56(%rcx)
	xorq	%rax, %rdx
	movq	-48(%rcx), %rax
	movq	%rdx, %rsi
	xorq	%r11, %rax
	mulq	-40(%rcx)
	xorq	%rax, %rdx
	movq	-32(%rcx), %rax
	movq	%rdx, %r11
	xorq	%r8, %rax
	mulq	-24(%rcx)
	xorq	%rax, %rdx
	movq	-16(%rcx), %rax
	movq	%rdx, %r8
	xorq	%rdi, %rax
	mulq	-8(%rcx)
	movq	%rdx, %rdi
	xorq	%rax, %rdi
	subq	$1, %r10
	jne	.L8
	movq	%rsi, %rax
	popq	%r14
	popq	%r15
	xorq	%r9, %rax
	xorq	%r11, %rax
	xorq	%r8, %rax
	xorq	%rdi, %rax
	ret
	.size	lanes, .-lanes
	.p2align 4
	.globl	turned
	.type	turned, @function
turned:
	movdqu	16(%rdi), %xmm0
	movdqu	(%rdi), %xmm1
	xorl	%edx, %edx
	movaps	%xmm1, -40(%rsp)
	movaps	%xmm0, -24(%rsp)
	.p2align 4,,10
	.p2align 3
.L12:
	movq	%rdx, %rax
	salq	$5, %rax
	subq	%rdx, %rax
	movq	%rsi, %rdx
	andl	$3, %edx
	addq	-40(%rsp,%rdx,8), %rax
	movq	%rax, %rdx
	subq	$1, %rsi
	jne	.L12
	ret
	.size	turned, .-turned
	.p2align 4
	.globl	list
	.type	list, @function
list:
	xorl	%eax, %eax
	testq	%rdi, %rdi
	je	.L17
	.p2align 4,,10
	.p2align 3
.L16:
	addq	8(%rdi), %rax
	movq	(%rdi), %rdi
	testq	%rdi, %rdi
	jne	.L16
	ret
	.p2align 4,,10
	.p2align 3
.L17:
	ret
	.size	list, .-list
	.ident	"GCC: (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0"
	.section	.note.GNU-stack,"",@progbits
