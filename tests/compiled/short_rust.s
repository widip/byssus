	.section	.text._RNvCs1Y7DaGC1cwg_7___rustc17rust_begin_unwind,"ax",@progbits
	.hidden	_RNvCs1Y7DaGC1cwg_7___rustc17rust_begin_unwind
	.globl	_RNvCs1Y7DaGC1cwg_7___rustc17rust_begin_unwind
	.p2align	4
	.type	_RNvCs1Y7DaGC1cwg_7___rustc17rust_begin_unwind,@function
_RNvCs1Y7DaGC1cwg_7___rustc17rust_begin_unwind:
	.p2align	4
.LBB0_1:
	jmp	.LBB0_1
.Lfunc_end0:
	.size	_RNvCs1Y7DaGC1cwg_7___rustc17rust_begin_unwind, .Lfunc_end0-_RNvCs1Y7DaGC1cwg_7___rustc17rust_begin_unwind

	.section	.text.hash,"ax",@progbits
	.globl	hash
	.p2align	4
	.type	hash,@function
hash:
	movabsq	$4766890152743124950, %rcx
	cmpq	$3, %rdi
	jbe	.LBB1_1
	xorq	%rdi, %rcx
	cmpq	$7, %rdi
	jbe	.LBB1_5
	movq	(%rsi), %rdx
	movq	-8(%rsi,%rdi), %rax
	jmp	.LBB1_7
.LBB1_1:
	testq	%rdi, %rdi
	je	.LBB1_2
	movzbl	(%rsi), %eax
	shlq	$45, %rax
	movzbl	-1(%rsi,%rdi), %edx
	orq	%rax, %rdx
	movq	%rdi, %rax
	shrq	%rax
	movzbl	(%rsi,%rax), %eax
	jmp	.LBB1_7
.LBB1_5:
	movl	(%rsi), %edx
	movl	-4(%rsi,%rdi), %eax
	jmp	.LBB1_7
.LBB1_2:
	xorl	%eax, %eax
	xorl	%edx, %edx
.LBB1_7:
	xorq	%rcx, %rax
	movabsq	$-8378864009470890807, %rcx
	xorq	%rcx, %rdx
	mulq	%rdx
	movabsq	$-6148914691236517206, %rsi
	xorq	%rax, %rsi
	xorq	%rcx, %rdi
	xorq	%rdx, %rdi
	movq	%rdi, %rax
	mulq	%rsi
	xorq	%rdx, %rax
	retq
.Lfunc_end1:
	.size	hash, .Lfunc_end1-hash

	.section	.text.rust_long,"ax",@progbits
	.globl	rust_long
	.p2align	4
	.type	rust_long,@function
rust_long:
	pushq	%rbp
	pushq	%r15
	pushq	%r14
	pushq	%r13
	pushq	%r12
	pushq	%rbx
	movq	%rdx, %rcx
	movabsq	$-1800455987208640293, %r10
	movabsq	$-6884282663029611473, %r11
	movabsq	$5573817676018592327, %rbx
	movabsq	$3257665815644502181, %rdx
	movq	%rcx, %r15
	movq	%rcx, %rbp
	movq	%rcx, %r13
	movq	%rcx, %r14
	movq	%rcx, %r9
	movq	%rcx, %r8
	cmpq	$225, %rsi
	jb	.LBB2_1
	.p2align	4
.LBB2_5:
	movq	(%rdi), %rax
	xorq	8(%rdi), %r8
	xorq	%rdx, %rax
	mulq	%r8
	movq	%rdx, %r8
	xorq	24(%rdi), %r9
	xorq	%rax, %r8
	movq	16(%rdi), %rax
	movq	%rbx, %r12
	movq	%r11, %rbx
	movq	%r10, %r11
	movabsq	$-8378864009470890807, %r10
	xorq	%r10, %rax
	mulq	%r9
	movq	%rdx, %r9
	xorq	%rax, %r9
	movq	32(%rdi), %rax
	xorq	40(%rdi), %r14
	movabsq	$5418857496715711651, %rdx
	xorq	%rdx, %rax
	mulq	%r14
	movq	%rdx, %r14
	xorq	56(%rdi), %r13
	xorq	%rax, %r14
	movq	48(%rdi), %rax
	xorq	%r12, %rax
	mulq	%r13
	movq	%rdx, %r13
	xorq	%rax, %r13
	movq	64(%rdi), %rax
	xorq	72(%rdi), %rbp
	xorq	%rbx, %rax
	mulq	%rbp
	movq	%rdx, %rbp
	xorq	88(%rdi), %r15
	xorq	%rax, %rbp
	movq	80(%rdi), %rax
	xorq	%r11, %rax
	mulq	%r15
	movq	%rdx, %r15
	xorq	%rax, %r15
	movq	96(%rdi), %rax
	xorq	104(%rdi), %rcx
	movabsq	$-8003715239535429492, %rdx
	xorq	%rdx, %rax
	mulq	%rcx
	movq	%rdx, %rcx
	xorq	120(%rdi), %r8
	xorq	%rax, %rcx
	movq	112(%rdi), %rax
	movabsq	$3257665815644502181, %rdx
	xorq	%rdx, %rax
	mulq	%r8
	movq	%rdx, %r8
	xorq	%rax, %r8
	movq	128(%rdi), %rax
	xorq	136(%rdi), %r9
	xorq	%r10, %rax
	movq	%r11, %r10
	movq	%rbx, %r11
	movq	%r12, %rbx
	mulq	%r9
	xorq	152(%rdi), %r14
	movq	%rdx, %r9
	xorq	%rax, %r9
	movq	144(%rdi), %rax
	movabsq	$5418857496715711651, %rdx
	xorq	%rdx, %rax
	mulq	%r14
	movq	%rdx, %r14
	xorq	%rax, %r14
	movq	160(%rdi), %rax
	xorq	168(%rdi), %r13
	xorq	%r12, %rax
	mulq	%r13
	xorq	184(%rdi), %rbp
	movq	%rdx, %r13
	xorq	%rax, %r13
	movq	176(%rdi), %rax
	xorq	%r11, %rax
	mulq	%rbp
	movq	%rdx, %rbp
	xorq	%rax, %rbp
	movq	192(%rdi), %rax
	xorq	200(%rdi), %r15
	xorq	%r10, %rax
	mulq	%r15
	xorq	216(%rdi), %rcx
	movq	%rdx, %r15
	xorq	%rax, %r15
	movq	208(%rdi), %rax
	movabsq	$-8003715239535429492, %rdx
	xorq	%rdx, %rax
	mulq	%rcx
	movq	%rdx, %rcx
	movabsq	$3257665815644502181, %rdx
	xorq	%rax, %rcx
	addq	$224, %rdi
	addq	$-224, %rsi
	cmpq	$224, %rsi
	ja	.LBB2_5
.LBB2_1:
	cmpq	$112, %rsi
	jbe	.LBB2_3
	xorq	8(%rdi), %r8
	xorq	(%rdi), %rdx
	movq	%rdx, %rax
	mulq	%r8
	movq	%rax, %r12
	xorq	24(%rdi), %r9
	movq	16(%rdi), %rax
	movabsq	$-8378864009470890807, %r8
	xorq	%r8, %rax
	movq	%rdx, %r8
	mulq	%r9
	movq	%rax, -8(%rsp)
	xorq	%r12, %r8
	xorq	40(%rdi), %r14
	movq	32(%rdi), %rax
	movabsq	$5418857496715711651, %r9
	xorq	%r9, %rax
	movq	%rdx, %r9
	mulq	%r14
	movq	%rax, %r12
	xorq	56(%rdi), %r13
	xorq	-8(%rsp), %r9
	xorq	48(%rdi), %rbx
	movq	%rdx, %r14
	movq	%rbx, %rax
	mulq	%r13
	movq	%rax, %rbx
	xorq	72(%rdi), %rbp
	xorq	64(%rdi), %r11
	xorq	%r12, %r14
	movq	%rdx, %r13
	movq	%r11, %rax
	mulq	%rbp
	movq	%rax, %r11
	xorq	88(%rdi), %r15
	xorq	%rbx, %r13
	xorq	80(%rdi), %r10
	movq	%rdx, %rbp
	movq	%r10, %rax
	mulq	%r15
	xorq	%r11, %rbp
	movq	%rdx, %r15
	xorq	%rax, %r15
	xorq	104(%rdi), %rcx
	movabsq	$-8003715239535429492, %rax
	xorq	96(%rdi), %rax
	mulq	%rcx
	movq	%rdx, %rcx
	xorq	%rax, %rcx
	addq	$112, %rdi
	addq	$-112, %rsi
.LBB2_3:
	xorq	%rbp, %r15
	xorq	%rcx, %r15
	xorq	%r14, %r13
	xorq	%r8, %r9
	xorq	%r13, %r9
	xorq	%r15, %r9
	cmpq	$17, %rsi
	jb	.LBB2_4
	xorq	8(%rdi), %r9
	movq	(%rdi), %rax
	movabsq	$5418857496715711651, %rcx
	xorq	%rcx, %rax
	mulq	%r9
	movq	%rdx, %r9
	xorq	%rax, %r9
	cmpq	$33, %rsi
	movabsq	$-8378864009470890807, %r8
	jb	.LBB2_12
	xorq	24(%rdi), %r9
	movq	16(%rdi), %rax
	xorq	%rcx, %rax
	mulq	%r9
	movq	%rdx, %r9
	xorq	%rax, %r9
	cmpq	$49, %rsi
	jb	.LBB2_12
	xorq	40(%rdi), %r9
	movq	32(%rdi), %rax
	xorq	%r8, %rax
	mulq	%r9
	movq	%rdx, %r9
	xorq	%rax, %r9
	cmpq	$65, %rsi
	jb	.LBB2_12
	xorq	56(%rdi), %r9
	movq	48(%rdi), %rax
	xorq	%r8, %rax
	mulq	%r9
	movq	%rdx, %r9
	xorq	%rax, %r9
	cmpq	$81, %rsi
	jb	.LBB2_12
	xorq	72(%rdi), %r9
	xorq	64(%rdi), %rcx
	movq	%rcx, %rax
	mulq	%r9
	movq	%rdx, %r9
	xorq	%rax, %r9
	cmpq	$97, %rsi
	jb	.LBB2_12
	xorq	88(%rdi), %r9
	movq	80(%rdi), %rax
	xorq	%r8, %rax
	mulq	%r9
	movq	%rdx, %r9
	xorq	%rax, %r9
	jmp	.LBB2_12
.LBB2_4:
	movabsq	$-8378864009470890807, %r8
.LBB2_12:
	movq	-16(%rdi,%rsi), %rcx
	xorq	%rsi, %rcx
	xorq	%r8, %rcx
	xorq	-8(%rdi,%rsi), %r9
	movq	%r9, %rax
	mulq	%rcx
	movabsq	$-6148914691236517206, %rcx
	xorq	%rax, %rcx
	xorq	%r8, %rsi
	xorq	%rdx, %rsi
	movq	%rsi, %rax
	mulq	%rcx
	xorq	%rdx, %rax
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
.Lfunc_end2:
	.size	rust_long, .Lfunc_end2-rust_long

	.section	".note.GNU-stack","",@progbits
