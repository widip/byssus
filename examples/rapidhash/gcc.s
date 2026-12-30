	.file	"rapid.c"
	.text
	.p2align 4
	.globl	rapid
	.type	rapid, @function
rapid:
	movq	%rdx, %rax
	movq	%rdx, %r11
	pushq	%r15
	movq	%rdi, %rcx
	movabsq	$5418857496715711651, %r10
	pushq	%r14
	movabsq	$-8378864009470890807, %r8
	xorq	%r10, %rax
	pushq	%r13
	mulq	%r8
	pushq	%r12
	pushq	%rbp
	pushq	%rbx
	xorq	%rax, %r11
	xorq	%rdx, %r11
	cmpq	$16, %rdi
	ja	.L2
	cmpq	$3, %rdi
	ja	.L14
	movabsq	$-8378864009470890807, %r12
	xorl	%r13d, %r13d
	testq	%rdi, %rdi
	je	.L5
	movzbl	(%rsi), %eax
	movzbl	-1(%rsi,%rdi), %r12d
	xorl	%r13d, %r13d
	salq	$45, %rax
	orq	%rax, %r12
	movq	%rdi, %rax
	shrq	%rax
	xorq	%r8, %r12
	movzbl	(%rsi,%rax), %eax
	xorq	%rax, %r11
.L5:
	movq	%r13, %rsi
	movq	%r11, %rax
	popq	%rbx
	popq	%rbp
	mulq	%r12
	popq	%r12
	popq	%r13
	imulq	%r11, %rsi
	popq	%r14
	popq	%r15
	movq	%rax, %rdi
	addq	%rdx, %rsi
	movq	%rdi, %rax
	movabsq	$-8378864009470890807, %rdx
	xorq	%rsi, %rcx
	xorq	%rdx, %rcx
	movabsq	$-6148914691236517206, %rdx
	xorq	%rdx, %rax
	mulq	%rcx
	xorq	%rdx, %rax
	ret
	.p2align 4,,10
	.p2align 3
.L14:
	xorq	%rdi, %r11
	cmpq	$7, %rdi
	jbe	.L4
	xorq	(%rsi), %r8
	xorl	%r13d, %r13d
	xorq	-8(%rsi,%rdi), %r11
	movq	%r8, %r12
	jmp	.L5
	.p2align 4,,10
	.p2align 3
.L4:
	movl	(%rsi), %r12d
	movl	-4(%rsi,%rdi), %eax
	xorl	%r13d, %r13d
	xorq	%r8, %r12
	xorq	%rax, %r11
	jmp	.L5
	.p2align 4,,10
	.p2align 3
.L2:
	cmpq	$112, %rdi
	jbe	.L6
	movq	%r11, %r15
	movq	%r11, %r14
	movq	%r11, %rbp
	movq	%r11, %rbx
	movq	%r11, %r9
	movq	%r11, %rdi
	.p2align 4,,10
	.p2align 3
.L7:
	xorq	8(%rsi), %r11
	xorq	24(%rsi), %rdi
	subq	$112, %rcx
	addq	$112, %rsi
	movabsq	$3257665815644502181, %rax
	xorq	-112(%rsi), %rax
	xorq	-72(%rsi), %r9
	mulq	%r11
	xorq	-56(%rsi), %rbx
	xorq	-40(%rsi), %rbp
	xorq	-24(%rsi), %r14
	xorq	-8(%rsi), %r15
	movq	%rdx, %r11
	xorq	%rax, %r11
	movq	-96(%rsi), %rax
	xorq	%r8, %rax
	mulq	%rdi
	movq	%rdx, %rdi
	xorq	%rax, %rdi
	movq	-80(%rsi), %rax
	xorq	%r10, %rax
	mulq	%r9
	movq	%rdx, %r9
	xorq	%rax, %r9
	movabsq	$5573817676018592327, %rax
	xorq	-64(%rsi), %rax
	mulq	%rbx
	movq	%rdx, %rbx
	xorq	%rax, %rbx
	movabsq	$-6884282663029611473, %rax
	xorq	-48(%rsi), %rax
	mulq	%rbp
	movq	%rdx, %rbp
	xorq	%rax, %rbp
	movabsq	$-1800455987208640293, %rax
	xorq	-32(%rsi), %rax
	mulq	%r14
	movq	%rdx, %r14
	xorq	%rax, %r14
	movabsq	$-8003715239535429492, %rax
	xorq	-16(%rsi), %rax
	mulq	%r15
	movq	%rdx, %r15
	xorq	%rax, %r15
	cmpq	$112, %rcx
	ja	.L7
	movq	%r11, %rax
	xorq	%rdi, %rax
	xorq	%r9, %rax
	xorq	%rbx, %rax
	xorq	%rbp, %rax
	xorq	%r14, %rax
	xorq	%r15, %rax
	movq	%rax, %r11
	cmpq	$16, %rcx
	ja	.L6
.L8:
	movq	-16(%rsi,%rcx), %r12
	xorl	%r13d, %r13d
	xorq	-8(%rsi,%rcx), %r11
	movabsq	$-8378864009470890807, %rax
	xorq	%rcx, %r12
	xorq	%rax, %r12
	jmp	.L5
	.p2align 4,,10
	.p2align 3
.L6:
	movq	(%rsi), %rax
	xorq	8(%rsi), %r11
	movabsq	$5418857496715711651, %rdi
	xorq	%rdi, %rax
	mulq	%r11
	movq	%rdx, %r11
	xorq	%rax, %r11
	cmpq	$32, %rcx
	jbe	.L8
	movq	16(%rsi), %rax
	xorq	24(%rsi), %r11
	xorq	%rdi, %rax
	mulq	%r11
	movq	%rdx, %r11
	xorq	%rax, %r11
	cmpq	$48, %rcx
	jbe	.L8
	movq	32(%rsi), %rax
	xorq	40(%rsi), %r11
	movabsq	$-8378864009470890807, %r8
	xorq	%r8, %rax
	mulq	%r11
	movq	%rdx, %r11
	xorq	%rax, %r11
	cmpq	$64, %rcx
	jbe	.L8
	movq	48(%rsi), %rax
	xorq	56(%rsi), %r11
	xorq	%r8, %rax
	mulq	%r11
	movq	%rdx, %r11
	xorq	%rax, %r11
	cmpq	$80, %rcx
	jbe	.L8
	movq	64(%rsi), %rax
	xorq	72(%rsi), %r11
	xorq	%rdi, %rax
	mulq	%r11
	movq	%rdx, %r11
	xorq	%rax, %r11
	cmpq	$96, %rcx
	jbe	.L8
	movq	80(%rsi), %rax
	xorq	88(%rsi), %r11
	xorq	%r8, %rax
	mulq	%r11
	movq	%rdx, %r11
	xorq	%rax, %r11
	jmp	.L8
	.size	rapid, .-rapid
	.p2align 4
	.globl	micro
	.type	micro, @function
micro:
	movq	%rdx, %rax
	movq	%rdi, %rcx
	movq	%rsi, %rdi
	movq	%rdx, %rsi
	movabsq	$5418857496715711651, %r11
	pushq	%r14
	movabsq	$-8378864009470890807, %r10
	xorq	%r11, %rax
	pushq	%r13
	mulq	%r10
	pushq	%r12
	pushq	%rbp
	pushq	%rbx
	xorq	%rax, %rsi
	xorq	%rdx, %rsi
	cmpq	$16, %rcx
	ja	.L16
	cmpq	$3, %rcx
	ja	.L27
	movabsq	$-8378864009470890807, %r8
	xorl	%r9d, %r9d
	testq	%rcx, %rcx
	je	.L19
	movzbl	(%rdi), %eax
	movzbl	-1(%rdi,%rcx), %r8d
	xorl	%r9d, %r9d
	salq	$45, %rax
	orq	%rax, %r8
	movq	%rcx, %rax
	shrq	%rax
	xorq	%r10, %r8
	movzbl	(%rdi,%rax), %eax
	xorq	%rax, %rsi
.L19:
	movq	%r9, %rdi
	movq	%rsi, %rax
	mulq	%r8
	imulq	%rsi, %rdi
	movq	%rax, %rbx
	addq	%rdx, %rdi
	movq	%rbx, %rax
	popq	%rbx
	popq	%rbp
	movabsq	$-8378864009470890807, %rdx
	xorq	%rdi, %rcx
	popq	%r12
	popq	%r13
	xorq	%rdx, %rcx
	popq	%r14
	movabsq	$-6148914691236517206, %rdx
	xorq	%rdx, %rax
	mulq	%rcx
	xorq	%rdx, %rax
	ret
	.p2align 4,,10
	.p2align 3
.L27:
	movq	%rsi, %rax
	xorq	%rcx, %rax
	cmpq	$7, %rcx
	jbe	.L18
	xorq	(%rdi), %r10
	xorq	-8(%rdi,%rcx), %rax
	xorl	%r9d, %r9d
	movq	%r10, %r8
	movq	%rax, %rsi
	jmp	.L19
	.p2align 4,,10
	.p2align 3
.L18:
	movl	-4(%rdi,%rcx), %edx
	movl	(%rdi), %r8d
	xorl	%r9d, %r9d
	xorq	%rax, %rdx
	xorq	%r10, %r8
	movq	%rdx, %rsi
	jmp	.L19
	.p2align 4,,10
	.p2align 3
.L16:
	cmpq	$80, %rcx
	jbe	.L20
	movq	%rsi, %r9
	movq	%rsi, %rbx
	movq	%rsi, %rbp
	movq	%rsi, %r8
	movabsq	$3257665815644502181, %r14
	movabsq	$5573817676018592327, %r13
	movabsq	$-6884282663029611473, %r12
	.p2align 4,,10
	.p2align 3
.L21:
	movq	(%rdi), %rax
	xorq	8(%rdi), %rsi
	subq	$80, %rcx
	addq	$80, %rdi
	xorq	-56(%rdi), %r8
	xorq	-40(%rdi), %rbp
	xorq	%r14, %rax
	xorq	-24(%rdi), %rbx
	xorq	-8(%rdi), %r9
	mulq	%rsi
	movq	%rdx, %rsi
	xorq	%rax, %rsi
	movq	-64(%rdi), %rax
	xorq	%r10, %rax
	mulq	%r8
	movq	%rdx, %r8
	xorq	%rax, %r8
	movq	-48(%rdi), %rax
	xorq	%r11, %rax
	mulq	%rbp
	movq	%rdx, %rbp
	xorq	%rax, %rbp
	movq	-32(%rdi), %rax
	xorq	%r13, %rax
	mulq	%rbx
	movq	%rdx, %rbx
	xorq	%rax, %rbx
	movq	-16(%rdi), %rax
	xorq	%r12, %rax
	mulq	%r9
	movq	%rdx, %r9
	xorq	%rax, %r9
	cmpq	$80, %rcx
	ja	.L21
	xorq	%rsi, %r8
	xorq	%rbp, %r8
	xorq	%rbx, %r8
	movq	%r8, %rsi
	xorq	%r9, %rsi
	cmpq	$16, %rcx
	ja	.L20
.L22:
	movq	-16(%rdi,%rcx), %r8
	xorl	%r9d, %r9d
	xorq	-8(%rdi,%rcx), %rsi
	movabsq	$-8378864009470890807, %rax
	xorq	%rcx, %r8
	xorq	%rax, %r8
	jmp	.L19
	.p2align 4,,10
	.p2align 3
.L20:
	movq	(%rdi), %r10
	movq	8(%rdi), %rax
	movabsq	$5418857496715711651, %r8
	xorq	%r8, %r10
	xorq	%rsi, %rax
	mulq	%r10
	movq	%rax, %r10
	movq	%rdx, %rax
	xorq	%r10, %rax
	movq	%rax, %rsi
	cmpq	$32, %rcx
	jbe	.L22
	xorq	16(%rdi), %r8
	xorq	24(%rdi), %rax
	mulq	%r8
	movq	%rax, %r8
	movq	%rdx, %rax
	xorq	%r8, %rax
	movq	%rax, %rsi
	cmpq	$48, %rcx
	jbe	.L22
	movq	32(%rdi), %r10
	xorq	40(%rdi), %rax
	movabsq	$-8378864009470890807, %r8
	xorq	%r8, %r10
	mulq	%r10
	movq	%rax, %r10
	movq	%rdx, %rax
	xorq	%r10, %rax
	movq	%rax, %rsi
	cmpq	$64, %rcx
	jbe	.L22
	xorq	48(%rdi), %r8
	xorq	56(%rdi), %rax
	mulq	%r8
	movq	%rax, %r8
	movq	%rdx, %rax
	xorq	%r8, %rax
	movq	%rax, %rsi
	jmp	.L22
	.size	micro, .-micro
	.p2align 4
	.globl	nano
	.type	nano, @function
nano:
	movq	%rdx, %rax
	movq	%rdi, %rcx
	movq	%rsi, %rdi
	movq	%rdx, %rsi
	movabsq	$5418857496715711651, %r11
	pushq	%r13
	movabsq	$-8378864009470890807, %r10
	xorq	%r11, %rax
	pushq	%r12
	mulq	%r10
	pushq	%rbx
	xorq	%rax, %rsi
	xorq	%rdx, %rsi
	cmpq	$16, %rcx
	ja	.L29
	cmpq	$3, %rcx
	ja	.L40
	movabsq	$-8378864009470890807, %r8
	xorl	%r9d, %r9d
	testq	%rcx, %rcx
	je	.L32
	movzbl	(%rdi), %eax
	movzbl	-1(%rdi,%rcx), %r8d
	xorl	%r9d, %r9d
	salq	$45, %rax
	orq	%rax, %r8
	movq	%rcx, %rax
	shrq	%rax
	xorq	%r10, %r8
	movzbl	(%rdi,%rax), %eax
	xorq	%rax, %rsi
.L32:
	movq	%r9, %rdi
	movq	%rsi, %rax
	mulq	%r8
	imulq	%rsi, %rdi
	movq	%rax, %rbx
	addq	%rdx, %rdi
	movq	%rbx, %rax
	popq	%rbx
	popq	%r12
	movabsq	$-8378864009470890807, %rdx
	xorq	%rdi, %rcx
	popq	%r13
	xorq	%rdx, %rcx
	movabsq	$-6148914691236517206, %rdx
	xorq	%rdx, %rax
	mulq	%rcx
	xorq	%rdx, %rax
	ret
	.p2align 4,,10
	.p2align 3
.L40:
	movq	%rsi, %rax
	xorq	%rcx, %rax
	cmpq	$7, %rcx
	jbe	.L31
	xorq	(%rdi), %r10
	xorq	-8(%rdi,%rcx), %rax
	xorl	%r9d, %r9d
	movq	%r10, %r8
	movq	%rax, %rsi
	jmp	.L32
	.p2align 4,,10
	.p2align 3
.L31:
	movl	-4(%rdi,%rcx), %edx
	movl	(%rdi), %r8d
	xorl	%r9d, %r9d
	xorq	%rax, %rdx
	xorq	%r10, %r8
	movq	%rdx, %rsi
	jmp	.L32
	.p2align 4,,10
	.p2align 3
.L29:
	cmpq	$48, %rcx
	jbe	.L33
	movabsq	$3257665815644502181, %rbx
	movq	%rsi, %r9
	movq	%rsi, %r8
	.p2align 4,,10
	.p2align 3
.L34:
	movq	(%rdi), %r12
	movq	8(%rdi), %rax
	subq	$48, %rcx
	addq	$48, %rdi
	xorq	-24(%rdi), %r8
	xorq	-8(%rdi), %r9
	xorq	%rbx, %r12
	xorq	%rsi, %rax
	mulq	%r12
	movq	%rax, %r12
	movq	%rdx, %rax
	xorq	%r12, %rax
	movq	%rax, %rsi
	movq	-32(%rdi), %rax
	xorq	%r10, %rax
	mulq	%r8
	movq	%rdx, %r8
	xorq	%rax, %r8
	movq	-16(%rdi), %rax
	xorq	%r11, %rax
	mulq	%r9
	movq	%rdx, %r9
	xorq	%rax, %r9
	cmpq	$48, %rcx
	ja	.L34
	xorq	%rsi, %r8
	movq	%r9, %rsi
	xorq	%r8, %rsi
	cmpq	$16, %rcx
	ja	.L33
.L35:
	movq	-16(%rdi,%rcx), %r8
	xorl	%r9d, %r9d
	xorq	-8(%rdi,%rcx), %rsi
	movabsq	$-8378864009470890807, %rax
	xorq	%rcx, %r8
	xorq	%rax, %r8
	jmp	.L32
	.p2align 4,,10
	.p2align 3
.L33:
	movq	(%rdi), %r10
	movq	8(%rdi), %rax
	movabsq	$5418857496715711651, %r8
	xorq	%r8, %r10
	xorq	%rsi, %rax
	mulq	%r10
	movq	%rax, %r10
	movq	%rdx, %rax
	xorq	%r10, %rax
	movq	%rax, %rsi
	cmpq	$32, %rcx
	jbe	.L35
	xorq	16(%rdi), %r8
	xorq	24(%rdi), %rax
	mulq	%r8
	movq	%rax, %r8
	movq	%rdx, %rax
	xorq	%r8, %rax
	movq	%rax, %rsi
	jmp	.L35
	.size	nano, .-nano
	.p2align 4
	.globl	hash
	.type	hash, @function
hash:
	pushq	%r15
	movq	%rdi, %rcx
	pushq	%r14
	pushq	%r13
	pushq	%r12
	pushq	%rbp
	pushq	%rbx
	cmpq	$16, %rdi
	ja	.L42
	cmpq	$3, %rdi
	ja	.L55
	movabsq	$4331050835290082732, %r8
	xorl	%r9d, %r9d
	movabsq	$2601677463808768265, %rbx
	testq	%rdi, %rdi
	je	.L45
	movzbl	(%rsi), %edx
	movzbl	-1(%rsi,%rdi), %eax
	salq	$45, %rdx
	orq	%rdx, %rax
	movabsq	$-8378864009470890807, %rdx
	xorq	%rdx, %rax
	movq	%rdi, %rdx
	shrq	%rdx
	movzbl	(%rsi,%rdx), %edx
	movabsq	$4766890152743124950, %rsi
	xorq	%rsi, %rdx
.L54:
	movabsq	$-6148914691236517206, %rsi
	mulq	%rdx
	xorl	%r9d, %r9d
	xorq	%rsi, %rax
	movq	%rdx, %rbx
	movq	%rax, %r8
.L45:
	movabsq	$-8378864009470890807, %rdx
	movq	%rcx, %rax
	movq	%r9, %rcx
	xorq	%rbx, %rax
	popq	%rbx
	popq	%rbp
	xorq	%rdx, %rax
	popq	%r12
	popq	%r13
	imulq	%rax, %rcx
	popq	%r14
	popq	%r15
	mulq	%r8
	addq	%rdx, %rcx
	xorq	%rcx, %rax
	ret
	.p2align 4,,10
	.p2align 3
.L55:
	movabsq	$4766890152743124950, %rdx
	xorq	%rdi, %rdx
	cmpq	$7, %rdi
	jbe	.L44
	movq	-8(%rsi,%rdi), %rax
	xorq	%rdx, %rax
	movabsq	$-8378864009470890807, %rdx
	xorq	(%rsi), %rdx
	jmp	.L54
	.p2align 4,,10
	.p2align 3
.L44:
	movl	-4(%rsi,%rdi), %eax
	xorq	%rdx, %rax
	movl	(%rsi), %edx
	movabsq	$-8378864009470890807, %rsi
	xorq	%rsi, %rdx
	jmp	.L54
	.p2align 4,,10
	.p2align 3
.L42:
	cmpq	$112, %rdi
	jbe	.L50
	movabsq	$4766890152743124950, %r8
	movabsq	$3257665815644502181, %r12
	movabsq	$-8378864009470890807, %r13
	movabsq	$5418857496715711651, %r14
	movq	%r8, %rbp
	movq	%r8, %rbx
	movq	%r8, %r9
	movq	%r8, %r10
	movabsq	$5573817676018592327, %r15
	movq	%r8, %r11
	movq	%r8, %rdi
	.p2align 4,,10
	.p2align 3
.L47:
	movq	(%rsi), %rax
	xorq	8(%rsi), %rdi
	subq	$112, %rcx
	addq	$112, %rsi
	xorq	-88(%rsi), %r11
	xorq	-72(%rsi), %r10
	xorq	%r12, %rax
	xorq	-56(%rsi), %r9
	xorq	-40(%rsi), %rbx
	mulq	%rdi
	xorq	-24(%rsi), %rbp
	xorq	-8(%rsi), %r8
	movq	%rdx, %rdi
	xorq	%rax, %rdi
	movq	-96(%rsi), %rax
	xorq	%r13, %rax
	mulq	%r11
	movq	%rdx, %r11
	xorq	%rax, %r11
	movq	-80(%rsi), %rax
	xorq	%r14, %rax
	mulq	%r10
	movq	%rdx, %r10
	xorq	%rax, %r10
	movq	-64(%rsi), %rax
	xorq	%r15, %rax
	mulq	%r9
	movq	%rdx, %r9
	xorq	%rax, %r9
	movabsq	$-6884282663029611473, %rax
	xorq	-48(%rsi), %rax
	mulq	%rbx
	movq	%rdx, %rbx
	xorq	%rax, %rbx
	movabsq	$-1800455987208640293, %rax
	xorq	-32(%rsi), %rax
	mulq	%rbp
	movq	%rdx, %rbp
	xorq	%rax, %rbp
	movabsq	$-8003715239535429492, %rax
	xorq	-16(%rsi), %rax
	mulq	%r8
	movq	%rdx, %r8
	xorq	%rax, %r8
	cmpq	$112, %rcx
	ja	.L47
	xorq	%r11, %rdi
	movq	%rdi, %rdx
	xorq	%r10, %rdx
	xorq	%r9, %rdx
	xorq	%rbx, %rdx
	xorq	%rbp, %rdx
	xorq	%r8, %rdx
	cmpq	$16, %rcx
	ja	.L46
.L48:
	movq	-16(%rsi,%rcx), %rax
	xorq	-8(%rsi,%rcx), %rdx
	movabsq	$-8378864009470890807, %rdi
	xorq	%rcx, %rax
	xorq	%rdi, %rax
	jmp	.L54
	.p2align 4,,10
	.p2align 3
.L50:
	movabsq	$4766890152743124950, %rdx
.L46:
	movq	(%rsi), %rax
	xorq	8(%rsi), %rdx
	movabsq	$5418857496715711651, %rdi
	xorq	%rdi, %rax
	mulq	%rdx
	xorq	%rax, %rdx
	cmpq	$32, %rcx
	jbe	.L48
	movq	16(%rsi), %rax
	xorq	24(%rsi), %rdx
	xorq	%rdi, %rax
	mulq	%rdx
	xorq	%rax, %rdx
	cmpq	$48, %rcx
	jbe	.L48
	movq	32(%rsi), %rax
	xorq	40(%rsi), %rdx
	movabsq	$-8378864009470890807, %r8
	xorq	%r8, %rax
	mulq	%rdx
	xorq	%rax, %rdx
	cmpq	$64, %rcx
	jbe	.L48
	movq	48(%rsi), %rax
	xorq	56(%rsi), %rdx
	xorq	%r8, %rax
	mulq	%rdx
	xorq	%rax, %rdx
	cmpq	$80, %rcx
	jbe	.L48
	movq	64(%rsi), %rax
	xorq	%rdi, %rax
	movq	72(%rsi), %rdi
	xorq	%rdx, %rdi
	mulq	%rdi
	xorq	%rax, %rdx
	cmpq	$96, %rcx
	jbe	.L48
	movq	80(%rsi), %rax
	movq	88(%rsi), %rdi
	xorq	%r8, %rax
	xorq	%rdx, %rdi
	mulq	%rdi
	xorq	%rax, %rdx
	jmp	.L48
	.size	hash, .-hash
	.ident	"GCC: (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0"
	.section	.note.GNU-stack,"",@progbits
