	.text
	.file	"rapid.c"
	.globl	rapid                           # -- Begin function rapid
	.p2align	4, 0x90
	.type	rapid,@function
rapid:                                  # @rapid
# %bb.0:
	pushq	%rbp
	pushq	%r15
	pushq	%r14
	pushq	%r13
	pushq	%r12
	pushq	%rbx
	movq	%rdx, %rcx
	movabsq	$-8378864009470890807, %r15     # imm = 0x8BB84B93962EACC9
	movabsq	$5418857496715711651, %r12      # imm = 0x4B33A62ED433D4A3
	movq	%rdx, %rax
	xorq	%r12, %rax
	mulq	%r15
	xorq	%rcx, %rdx
	xorq	%rax, %rdx
	cmpq	$16, %rdi
	ja	.LBB0_8
# %bb.1:
	cmpq	$4, %rdi
	jb	.LBB0_5
# %bb.2:
	xorq	%rdi, %rdx
	cmpq	$8, %rdi
	jb	.LBB0_4
# %bb.3:
	movq	(%rsi), %rcx
.LBB0_19:
	movq	-8(%rsi,%rdi), %rax
	jmp	.LBB0_20
.LBB0_5:
	testq	%rdi, %rdi
	je	.LBB0_6
# %bb.7:
	movzbl	(%rsi), %eax
	shlq	$45, %rax
	movzbl	-1(%rsi,%rdi), %ecx
	orq	%rax, %rcx
	movq	%rdi, %rax
	shrq	%rax
	movzbl	(%rsi,%rax), %eax
	jmp	.LBB0_20
.LBB0_4:
	movl	(%rsi), %ecx
	movl	-4(%rsi,%rdi), %eax
	jmp	.LBB0_20
.LBB0_6:
	xorl	%ecx, %ecx
	xorl	%eax, %eax
	xorl	%edi, %edi
.LBB0_20:
	xorq	%rdx, %rax
	xorq	%r15, %rcx
	mulq	%rcx
	movabsq	$-6148914691236517206, %rcx     # imm = 0xAAAAAAAAAAAAAAAA
	xorq	%rax, %rcx
	xorq	%r15, %rdi
	xorq	%rdx, %rdi
	movq	%rdi, %rax
	mulq	%rcx
	xorq	%rdx, %rax
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
.LBB0_8:
	cmpq	$113, %rdi
	jb	.LBB0_12
# %bb.9:
	movabsq	$-1800455987208640293, %rbp     # imm = 0xE7037ED1A0B428DB
	movabsq	$-8003715239535429492, %r13     # imm = 0x90ED1765281C388C
	movq	%rdx, %r9
	movq	%rdx, %rcx
	movq	%rdx, %rbx
	movq	%rdx, %r8
	movq	%rdx, %r11
	movq	%rdx, %r10
.LBB0_10:                               # =>This Inner Loop Header: Depth=1
	movq	(%rsi), %r14
	movabsq	$3257665815644502181, %rax      # imm = 0x2D358DCCAA6C78A5
	xorq	%rax, %r14
	xorq	8(%rsi), %rdx
	movq	%rdx, %rax
	mulq	%r14
	movq	%rdx, %r14
	xorq	%rax, %r14
	movq	16(%rsi), %rdx
	xorq	24(%rsi), %r9
	xorq	%r15, %rdx
	movq	%r9, %rax
	mulq	%rdx
	movq	%rdx, %r9
	xorq	%rax, %r9
	movq	32(%rsi), %rdx
	xorq	%r12, %rdx
	xorq	40(%rsi), %rcx
	movq	%rcx, %rax
	mulq	%rdx
	movq	%rdx, %rcx
	xorq	%rax, %rcx
	movq	48(%rsi), %rdx
	xorq	56(%rsi), %rbx
	movabsq	$5573817676018592327, %rax      # imm = 0x4D5A2DA51DE1AA47
	xorq	%rax, %rdx
	movq	%rbx, %rax
	mulq	%rdx
	movq	%rdx, %rbx
	xorq	%rax, %rbx
	movq	64(%rsi), %rdx
	movabsq	$-6884282663029611473, %rax     # imm = 0xA0761D6478BD642F
	xorq	%rax, %rdx
	xorq	72(%rsi), %r8
	movq	%r8, %rax
	mulq	%rdx
	movq	%rdx, %r8
	xorq	%rax, %r8
	movq	80(%rsi), %rdx
	xorq	88(%rsi), %r11
	xorq	%rbp, %rdx
	movq	%r11, %rax
	mulq	%rdx
	movq	%rdx, %r11
	xorq	%rax, %r11
	movq	96(%rsi), %rdx
	xorq	%r13, %rdx
	xorq	104(%rsi), %r10
	movq	%r10, %rax
	mulq	%rdx
	movq	%rdx, %r10
	movq	%r14, %rdx
	xorq	%rax, %r10
	addq	$112, %rsi
	addq	$-112, %rdi
	cmpq	$112, %rdi
	ja	.LBB0_10
# %bb.11:
	xorq	%rdx, %r9
	xorq	%rbx, %rcx
	xorq	%r9, %rcx
	xorq	%r11, %r8
	xorq	%r10, %r8
	xorq	%rcx, %r8
	movq	%r8, %rdx
	cmpq	$17, %rdi
	jb	.LBB0_18
.LBB0_12:
	movq	(%rsi), %rcx
	xorq	8(%rsi), %rdx
	xorq	%r12, %rcx
	movq	%rdx, %rax
	mulq	%rcx
	xorq	%rax, %rdx
	cmpq	$33, %rdi
	jb	.LBB0_18
# %bb.13:
	movq	16(%rsi), %rcx
	xorq	24(%rsi), %rdx
	xorq	%r12, %rcx
	movq	%rdx, %rax
	mulq	%rcx
	xorq	%rax, %rdx
	cmpq	$49, %rdi
	jb	.LBB0_18
# %bb.14:
	movq	32(%rsi), %rcx
	xorq	40(%rsi), %rdx
	xorq	%r15, %rcx
	movq	%rdx, %rax
	mulq	%rcx
	xorq	%rax, %rdx
	cmpq	$65, %rdi
	jb	.LBB0_18
# %bb.15:
	movq	48(%rsi), %rcx
	xorq	56(%rsi), %rdx
	xorq	%r15, %rcx
	movq	%rdx, %rax
	mulq	%rcx
	xorq	%rax, %rdx
	cmpq	$81, %rdi
	jb	.LBB0_18
# %bb.16:
	xorq	64(%rsi), %r12
	movq	%rdx, %rax
	xorq	72(%rsi), %rax
	mulq	%r12
	xorq	%rax, %rdx
	cmpq	$97, %rdi
	jb	.LBB0_18
# %bb.17:
	movq	80(%rsi), %rcx
	movq	%rdx, %rax
	xorq	88(%rsi), %rax
	xorq	%r15, %rcx
	mulq	%rcx
	xorq	%rax, %rdx
.LBB0_18:
	movq	-16(%rsi,%rdi), %rcx
	xorq	%rdi, %rcx
	jmp	.LBB0_19
.Lfunc_end0:
	.size	rapid, .Lfunc_end0-rapid
                                        # -- End function
	.globl	micro                           # -- Begin function micro
	.p2align	4, 0x90
	.type	micro,@function
micro:                                  # @micro
# %bb.0:
	pushq	%r15
	pushq	%r14
	pushq	%r13
	pushq	%r12
	pushq	%rbx
	movq	%rdx, %rcx
	movabsq	$-8378864009470890807, %rbx     # imm = 0x8BB84B93962EACC9
	movabsq	$5418857496715711651, %r14      # imm = 0x4B33A62ED433D4A3
	movq	%rdx, %rax
	xorq	%r14, %rax
	mulq	%rbx
	xorq	%rcx, %rdx
	xorq	%rax, %rdx
	cmpq	$16, %rdi
	ja	.LBB1_8
# %bb.1:
	cmpq	$4, %rdi
	jb	.LBB1_5
# %bb.2:
	xorq	%rdi, %rdx
	cmpq	$8, %rdi
	jb	.LBB1_4
# %bb.3:
	movq	(%rsi), %rcx
.LBB1_17:
	movq	-8(%rsi,%rdi), %rax
	jmp	.LBB1_18
.LBB1_5:
	testq	%rdi, %rdi
	je	.LBB1_6
# %bb.7:
	movzbl	(%rsi), %eax
	shlq	$45, %rax
	movzbl	-1(%rsi,%rdi), %ecx
	orq	%rax, %rcx
	movq	%rdi, %rax
	shrq	%rax
	movzbl	(%rsi,%rax), %eax
	jmp	.LBB1_18
.LBB1_4:
	movl	(%rsi), %ecx
	movl	-4(%rsi,%rdi), %eax
	jmp	.LBB1_18
.LBB1_6:
	xorl	%ecx, %ecx
	xorl	%eax, %eax
	xorl	%edi, %edi
.LBB1_18:
	xorq	%rdx, %rax
	xorq	%rbx, %rcx
	mulq	%rcx
	movabsq	$-6148914691236517206, %rcx     # imm = 0xAAAAAAAAAAAAAAAA
	xorq	%rax, %rcx
	xorq	%rbx, %rdi
	xorq	%rdx, %rdi
	movq	%rdi, %rax
	mulq	%rcx
	xorq	%rdx, %rax
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	retq
.LBB1_8:
	cmpq	$81, %rdi
	jb	.LBB1_12
# %bb.9:
	movabsq	$3257665815644502181, %r15      # imm = 0x2D358DCCAA6C78A5
	movabsq	$5573817676018592327, %r12      # imm = 0x4D5A2DA51DE1AA47
	movabsq	$-6884282663029611473, %r13     # imm = 0xA0761D6478BD642F
	movq	%rdx, %r8
	movq	%rdx, %rcx
	movq	%rdx, %r10
	movq	%rdx, %r9
.LBB1_10:                               # =>This Inner Loop Header: Depth=1
	movq	(%rsi), %r11
	xorq	%r15, %r11
	xorq	8(%rsi), %rdx
	movq	%rdx, %rax
	mulq	%r11
	movq	%rdx, %r11
	xorq	%rax, %r11
	movq	16(%rsi), %rdx
	xorq	24(%rsi), %r8
	xorq	%rbx, %rdx
	movq	%r8, %rax
	mulq	%rdx
	movq	%rdx, %r8
	xorq	%rax, %r8
	movq	32(%rsi), %rdx
	xorq	%r14, %rdx
	xorq	40(%rsi), %rcx
	movq	%rcx, %rax
	mulq	%rdx
	movq	%rdx, %rcx
	xorq	%rax, %rcx
	movq	48(%rsi), %rdx
	xorq	56(%rsi), %r10
	xorq	%r12, %rdx
	movq	%r10, %rax
	mulq	%rdx
	movq	%rdx, %r10
	xorq	%rax, %r10
	movq	64(%rsi), %rdx
	xorq	%r13, %rdx
	xorq	72(%rsi), %r9
	movq	%r9, %rax
	mulq	%rdx
	movq	%rdx, %r9
	movq	%r11, %rdx
	xorq	%rax, %r9
	addq	$80, %rsi
	addq	$-80, %rdi
	cmpq	$80, %rdi
	ja	.LBB1_10
# %bb.11:
	xorq	%rdx, %r8
	xorq	%r10, %rcx
	xorq	%r8, %rcx
	xorq	%r9, %rcx
	movq	%rcx, %rdx
	cmpq	$17, %rdi
	jb	.LBB1_16
.LBB1_12:
	movq	(%rsi), %rcx
	xorq	8(%rsi), %rdx
	xorq	%r14, %rcx
	movq	%rdx, %rax
	mulq	%rcx
	xorq	%rax, %rdx
	cmpq	$33, %rdi
	jb	.LBB1_16
# %bb.13:
	xorq	16(%rsi), %r14
	xorq	24(%rsi), %rdx
	movq	%rdx, %rax
	mulq	%r14
	xorq	%rax, %rdx
	cmpq	$49, %rdi
	jb	.LBB1_16
# %bb.14:
	movq	32(%rsi), %rcx
	xorq	40(%rsi), %rdx
	xorq	%rbx, %rcx
	movq	%rdx, %rax
	mulq	%rcx
	xorq	%rax, %rdx
	cmpq	$65, %rdi
	jb	.LBB1_16
# %bb.15:
	movq	48(%rsi), %rcx
	xorq	56(%rsi), %rdx
	xorq	%rbx, %rcx
	movq	%rdx, %rax
	mulq	%rcx
	xorq	%rax, %rdx
.LBB1_16:
	movq	-16(%rsi,%rdi), %rcx
	xorq	%rdi, %rcx
	jmp	.LBB1_17
.Lfunc_end1:
	.size	micro, .Lfunc_end1-micro
                                        # -- End function
	.globl	nano                            # -- Begin function nano
	.p2align	4, 0x90
	.type	nano,@function
nano:                                   # @nano
# %bb.0:
	movq	%rdx, %rcx
	movabsq	$-8378864009470890807, %r10     # imm = 0x8BB84B93962EACC9
	movabsq	$5418857496715711651, %r11      # imm = 0x4B33A62ED433D4A3
	movq	%rdx, %rax
	xorq	%r11, %rax
	mulq	%r10
	xorq	%rcx, %rdx
	xorq	%rax, %rdx
	cmpq	$16, %rdi
	ja	.LBB2_8
# %bb.1:
	cmpq	$4, %rdi
	jb	.LBB2_5
# %bb.2:
	xorq	%rdi, %rdx
	cmpq	$8, %rdi
	jb	.LBB2_4
# %bb.3:
	movq	(%rsi), %rcx
	movq	-8(%rsi,%rdi), %rax
	jmp	.LBB2_15
.LBB2_5:
	testq	%rdi, %rdi
	je	.LBB2_6
# %bb.7:
	movzbl	(%rsi), %eax
	shlq	$45, %rax
	movzbl	-1(%rsi,%rdi), %ecx
	orq	%rax, %rcx
	movq	%rdi, %rax
	shrq	%rax
	movzbl	(%rsi,%rax), %eax
	jmp	.LBB2_15
.LBB2_4:
	movl	(%rsi), %ecx
	movl	-4(%rsi,%rdi), %eax
	jmp	.LBB2_15
.LBB2_6:
	xorl	%ecx, %ecx
	xorl	%eax, %eax
	xorl	%edi, %edi
.LBB2_15:
	xorq	%rdx, %rax
	xorq	%r10, %rcx
	mulq	%rcx
	movabsq	$-6148914691236517206, %rcx     # imm = 0xAAAAAAAAAAAAAAAA
	xorq	%rax, %rcx
	xorq	%r10, %rdi
	xorq	%rdx, %rdi
	movq	%rdi, %rax
	mulq	%rcx
	xorq	%rdx, %rax
	retq
.LBB2_8:
	pushq	%rbx
	cmpq	$49, %rdi
	jb	.LBB2_12
# %bb.9:
	movabsq	$3257665815644502181, %rbx      # imm = 0x2D358DCCAA6C78A5
	movq	%rdx, %rcx
	movq	%rdx, %r8
.LBB2_10:                               # =>This Inner Loop Header: Depth=1
	movq	(%rsi), %r9
	xorq	%rbx, %r9
	xorq	8(%rsi), %rdx
	movq	%rdx, %rax
	mulq	%r9
	movq	%rdx, %r9
	xorq	%rax, %r9
	movq	16(%rsi), %rdx
	xorq	24(%rsi), %rcx
	xorq	%r10, %rdx
	movq	%rcx, %rax
	mulq	%rdx
	movq	%rdx, %rcx
	xorq	%rax, %rcx
	movq	32(%rsi), %rdx
	xorq	%r11, %rdx
	xorq	40(%rsi), %r8
	movq	%r8, %rax
	mulq	%rdx
	movq	%rdx, %r8
	movq	%r9, %rdx
	xorq	%rax, %r8
	addq	$48, %rsi
	addq	$-48, %rdi
	cmpq	$48, %rdi
	ja	.LBB2_10
# %bb.11:
	xorq	%rdx, %rcx
	xorq	%r8, %rcx
	movq	%rcx, %rdx
	cmpq	$17, %rdi
	jb	.LBB2_14
.LBB2_12:
	movq	(%rsi), %rcx
	xorq	8(%rsi), %rdx
	xorq	%r11, %rcx
	movq	%rdx, %rax
	mulq	%rcx
	xorq	%rax, %rdx
	cmpq	$33, %rdi
	jb	.LBB2_14
# %bb.13:
	xorq	16(%rsi), %r11
	xorq	24(%rsi), %rdx
	movq	%rdx, %rax
	mulq	%r11
	xorq	%rax, %rdx
.LBB2_14:
	movq	-16(%rsi,%rdi), %rcx
	xorq	%rdi, %rcx
	movq	-8(%rsi,%rdi), %rax
	popq	%rbx
	jmp	.LBB2_15
.Lfunc_end2:
	.size	nano, .Lfunc_end2-nano
                                        # -- End function
	.globl	hash                            # -- Begin function hash
	.p2align	4, 0x90
	.type	hash,@function
hash:                                   # @hash
# %bb.0:
	pushq	%rbp
	pushq	%r15
	pushq	%r14
	pushq	%r13
	pushq	%r12
	pushq	%rbx
	movabsq	$-8378864009470890807, %r15     # imm = 0x8BB84B93962EACC9
	movabsq	$4766890152743124950, %rcx      # imm = 0x422765567D8FBFD6
	cmpq	$16, %rdi
	ja	.LBB3_8
# %bb.1:
	cmpq	$4, %rdi
	jb	.LBB3_5
# %bb.2:
	xorq	%rdi, %rcx
	cmpq	$8, %rdi
	jb	.LBB3_4
# %bb.3:
	movq	(%rsi), %rdx
.LBB3_19:
	movq	-8(%rsi,%rdi), %rax
	jmp	.LBB3_20
.LBB3_5:
	testq	%rdi, %rdi
	je	.LBB3_6
# %bb.7:
	movzbl	(%rsi), %eax
	shlq	$45, %rax
	movzbl	-1(%rsi,%rdi), %edx
	orq	%rax, %rdx
	movq	%rdi, %rax
	shrq	%rax
	movzbl	(%rsi,%rax), %eax
	jmp	.LBB3_20
.LBB3_4:
	movl	(%rsi), %edx
	movl	-4(%rsi,%rdi), %eax
	jmp	.LBB3_20
.LBB3_6:
	xorl	%edx, %edx
	xorl	%eax, %eax
	xorl	%edi, %edi
.LBB3_20:
	xorq	%rcx, %rax
	xorq	%r15, %rdx
	mulq	%rdx
	movabsq	$-6148914691236517206, %rcx     # imm = 0xAAAAAAAAAAAAAAAA
	xorq	%rax, %rcx
	xorq	%r15, %rdi
	xorq	%rdx, %rdi
	movq	%rdi, %rax
	mulq	%rcx
	xorq	%rdx, %rax
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
.LBB3_8:
	movabsq	$5418857496715711651, %r12      # imm = 0x4B33A62ED433D4A3
	cmpq	$113, %rdi
	jb	.LBB3_12
# %bb.9:
	movabsq	$-1800455987208640293, %rbp     # imm = 0xE7037ED1A0B428DB
	movabsq	$-8003715239535429492, %r13     # imm = 0x90ED1765281C388C
	movq	%rcx, %r10
	movq	%rcx, %r8
	movq	%rcx, %r14
	movq	%rcx, %r9
	movq	%rcx, %rbx
	movq	%rcx, %r11
.LBB3_10:                               # =>This Inner Loop Header: Depth=1
	movq	(%rsi), %rdx
	movabsq	$3257665815644502181, %rax      # imm = 0x2D358DCCAA6C78A5
	xorq	%rax, %rdx
	xorq	8(%rsi), %rcx
	movq	%rcx, %rax
	mulq	%rdx
	movq	%rdx, %rcx
	xorq	%rax, %rcx
	movq	16(%rsi), %rdx
	xorq	24(%rsi), %r10
	xorq	%r15, %rdx
	movq	%r10, %rax
	mulq	%rdx
	movq	%rdx, %r10
	xorq	%rax, %r10
	movq	32(%rsi), %rdx
	xorq	%r12, %rdx
	xorq	40(%rsi), %r8
	movq	%r8, %rax
	mulq	%rdx
	movq	%rdx, %r8
	xorq	%rax, %r8
	movq	48(%rsi), %rdx
	xorq	56(%rsi), %r14
	movabsq	$5573817676018592327, %rax      # imm = 0x4D5A2DA51DE1AA47
	xorq	%rax, %rdx
	movq	%r14, %rax
	mulq	%rdx
	movq	%rdx, %r14
	xorq	%rax, %r14
	movq	64(%rsi), %rdx
	movabsq	$-6884282663029611473, %rax     # imm = 0xA0761D6478BD642F
	xorq	%rax, %rdx
	xorq	72(%rsi), %r9
	movq	%r9, %rax
	mulq	%rdx
	movq	%rdx, %r9
	xorq	%rax, %r9
	movq	80(%rsi), %rdx
	xorq	88(%rsi), %rbx
	xorq	%rbp, %rdx
	movq	%rbx, %rax
	mulq	%rdx
	movq	%rdx, %rbx
	xorq	%rax, %rbx
	movq	96(%rsi), %rdx
	xorq	%r13, %rdx
	xorq	104(%rsi), %r11
	movq	%r11, %rax
	mulq	%rdx
	movq	%rdx, %r11
	xorq	%rax, %r11
	addq	$112, %rsi
	addq	$-112, %rdi
	cmpq	$112, %rdi
	ja	.LBB3_10
# %bb.11:
	xorq	%rcx, %r10
	xorq	%r14, %r8
	xorq	%r10, %r8
	xorq	%rbx, %r9
	xorq	%r11, %r9
	xorq	%r8, %r9
	movq	%r9, %rcx
	cmpq	$17, %rdi
	jb	.LBB3_18
.LBB3_12:
	movq	(%rsi), %rdx
	xorq	8(%rsi), %rcx
	xorq	%r12, %rdx
	movq	%rcx, %rax
	mulq	%rdx
	movq	%rdx, %rcx
	xorq	%rax, %rcx
	cmpq	$33, %rdi
	jb	.LBB3_18
# %bb.13:
	movq	16(%rsi), %rdx
	xorq	24(%rsi), %rcx
	xorq	%r12, %rdx
	movq	%rcx, %rax
	mulq	%rdx
	movq	%rdx, %rcx
	xorq	%rax, %rcx
	cmpq	$49, %rdi
	jb	.LBB3_18
# %bb.14:
	movq	32(%rsi), %rdx
	xorq	40(%rsi), %rcx
	xorq	%r15, %rdx
	movq	%rcx, %rax
	mulq	%rdx
	movq	%rdx, %rcx
	xorq	%rax, %rcx
	cmpq	$65, %rdi
	jb	.LBB3_18
# %bb.15:
	movq	48(%rsi), %rdx
	xorq	56(%rsi), %rcx
	xorq	%r15, %rdx
	movq	%rcx, %rax
	mulq	%rdx
	movq	%rdx, %rcx
	xorq	%rax, %rcx
	cmpq	$81, %rdi
	jb	.LBB3_18
# %bb.16:
	xorq	64(%rsi), %r12
	xorq	72(%rsi), %rcx
	movq	%rcx, %rax
	mulq	%r12
	movq	%rdx, %rcx
	xorq	%rax, %rcx
	cmpq	$97, %rdi
	jb	.LBB3_18
# %bb.17:
	movq	80(%rsi), %rdx
	xorq	88(%rsi), %rcx
	xorq	%r15, %rdx
	movq	%rcx, %rax
	mulq	%rdx
	movq	%rdx, %rcx
	xorq	%rax, %rcx
.LBB3_18:
	movq	-16(%rsi,%rdi), %rdx
	xorq	%rdi, %rdx
	jmp	.LBB3_19
.Lfunc_end3:
	.size	hash, .Lfunc_end3-hash
                                        # -- End function
	.ident	"Ubuntu clang version 18.1.3 (1ubuntu1)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
