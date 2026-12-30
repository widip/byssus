	.text
	.file	"rapid.c"
	.globl	rapid                           # -- Begin function rapid
	.p2align	4, 0x90
	.type	rapid,@function
rapid:                                  # @rapid
# %bb.0:
	movq	%rdx, %rcx
	movabsq	$-8378864009470890807, %r8      # imm = 0x8BB84B93962EACC9
	movabsq	$5418857496715711651, %r9       # imm = 0x4B33A62ED433D4A3
	movq	%rdx, %rax
	xorq	%r9, %rax
	mulq	%r8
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
.LBB0_17:
	movq	-8(%rsi,%rdi), %rax
	jmp	.LBB0_18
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
	jmp	.LBB0_18
.LBB0_4:
	movl	(%rsi), %ecx
	movl	-4(%rsi,%rdi), %eax
	jmp	.LBB0_18
.LBB0_6:
	xorl	%ecx, %ecx
	xorl	%eax, %eax
.LBB0_18:
	xorq	%rdx, %rax
	xorq	%r8, %rcx
	mulq	%rcx
	movabsq	$-6148914691236517206, %rcx     # imm = 0xAAAAAAAAAAAAAAAA
	xorq	%rax, %rcx
	xorq	%r8, %rdi
	xorq	%rdx, %rdi
	movq	%rdi, %rax
	mulq	%rcx
	xorq	%rdx, %rax
	retq
.LBB0_8:
	cmpq	$113, %rdi
	jae	.LBB0_19
# %bb.9:
	movq	(%rsi), %rcx
	xorq	8(%rsi), %rdx
	xorq	%r9, %rcx
	movq	%rdx, %rax
	mulq	%rcx
	xorq	%rax, %rdx
	cmpq	$33, %rdi
	jb	.LBB0_16
# %bb.10:
	movq	16(%rsi), %rcx
	xorq	24(%rsi), %rdx
	xorq	%r9, %rcx
	movq	%rdx, %rax
	mulq	%rcx
	xorq	%rax, %rdx
	cmpq	$49, %rdi
	jb	.LBB0_16
# %bb.11:
	movq	32(%rsi), %rcx
	xorq	40(%rsi), %rdx
	xorq	%r8, %rcx
	movq	%rdx, %rax
	mulq	%rcx
	xorq	%rax, %rdx
	cmpq	$65, %rdi
	jb	.LBB0_16
# %bb.12:
	movq	48(%rsi), %rcx
	xorq	56(%rsi), %rdx
	xorq	%r8, %rcx
	movq	%rdx, %rax
	mulq	%rcx
	xorq	%rax, %rdx
	cmpq	$81, %rdi
	jb	.LBB0_16
# %bb.13:
	xorq	64(%rsi), %r9
	xorq	72(%rsi), %rdx
	movq	%rdx, %rax
	mulq	%r9
	xorq	%rax, %rdx
	movq	%rdi, %rcx
	cmpq	$97, %rdi
	jb	.LBB0_15
# %bb.14:
	movq	80(%rsi), %rdi
	xorq	88(%rsi), %rdx
	xorq	%r8, %rdi
	movq	%rdx, %rax
	mulq	%rdi
	xorq	%rax, %rdx
.LBB0_15:
	movq	%rcx, %rdi
.LBB0_16:
	movq	-16(%rsi,%rdi), %rcx
	xorq	%rdi, %rcx
	jmp	.LBB0_17
.LBB0_19:
	movq	%rdi, %rax
	movq	%rsi, %rdi
	movq	%rax, %rsi
	jmp	rapidhash_long                  # TAILCALL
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
	.section	.rodata.cst16,"aM",@progbits,16
	.p2align	4, 0x0                          # -- Begin function hash
.LCPI3_0:
	.quad	5418857496715711651             # 0x4b33a62ed433d4a3
	.quad	4766890152743124950             # 0x422765567d8fbfd6
	.text
	.globl	hash
	.p2align	4, 0x90
	.type	hash,@function
hash:                                   # @hash
# %bb.0:
	movabsq	$-8378864009470890807, %rcx     # imm = 0x8BB84B93962EACC9
	cmpq	$16, %rdi
	ja	.LBB3_8
# %bb.1:
	movabsq	$4766890152743124950, %rdx      # imm = 0x422765567D8FBFD6
	cmpq	$4, %rdi
	jb	.LBB3_5
# %bb.2:
	xorq	%rdi, %rdx
	cmpq	$8, %rdi
	jb	.LBB3_4
# %bb.3:
	movq	(%rsi), %r8
.LBB3_17:
	movq	-8(%rsi,%rdi), %rax
	jmp	.LBB3_18
.LBB3_5:
	testq	%rdi, %rdi
	je	.LBB3_6
# %bb.7:
	movzbl	(%rsi), %eax
	shlq	$45, %rax
	movzbl	-1(%rsi,%rdi), %r8d
	orq	%rax, %r8
	movq	%rdi, %rax
	shrq	%rax
	movzbl	(%rsi,%rax), %eax
	jmp	.LBB3_18
.LBB3_4:
	movl	(%rsi), %r8d
	movl	-4(%rsi,%rdi), %eax
	jmp	.LBB3_18
.LBB3_6:
	xorl	%r8d, %r8d
	xorl	%eax, %eax
.LBB3_18:
	xorq	%rdx, %rax
	xorq	%rcx, %r8
	mulq	%r8
	movabsq	$-6148914691236517206, %rsi     # imm = 0xAAAAAAAAAAAAAAAA
	xorq	%rax, %rsi
	xorq	%rcx, %rdi
	xorq	%rdx, %rdi
	movq	%rdi, %rax
	mulq	%rsi
	xorq	%rdx, %rax
	retq
.LBB3_8:
	cmpq	$113, %rdi
	jae	.LBB3_19
# %bb.9:
	movdqu	(%rsi), %xmm0
	pxor	.LCPI3_0(%rip), %xmm0
	movq	%xmm0, %rdx
	pshufd	$238, %xmm0, %xmm0              # xmm0 = xmm0[2,3,2,3]
	movq	%xmm0, %rax
	mulq	%rdx
	xorq	%rax, %rdx
	cmpq	$33, %rdi
	jb	.LBB3_16
# %bb.10:
	movabsq	$5418857496715711651, %r8       # imm = 0x4B33A62ED433D4A3
	movq	16(%rsi), %r9
	xorq	24(%rsi), %rdx
	xorq	%r8, %r9
	movq	%rdx, %rax
	mulq	%r9
	xorq	%rax, %rdx
	cmpq	$49, %rdi
	jb	.LBB3_16
# %bb.11:
	movq	32(%rsi), %r9
	xorq	40(%rsi), %rdx
	xorq	%rcx, %r9
	movq	%rdx, %rax
	mulq	%r9
	xorq	%rax, %rdx
	cmpq	$65, %rdi
	jb	.LBB3_16
# %bb.12:
	movq	48(%rsi), %r9
	xorq	56(%rsi), %rdx
	xorq	%rcx, %r9
	movq	%rdx, %rax
	mulq	%r9
	xorq	%rax, %rdx
	cmpq	$81, %rdi
	jb	.LBB3_16
# %bb.13:
	xorq	64(%rsi), %r8
	xorq	72(%rsi), %rdx
	movq	%rdx, %rax
	mulq	%r8
	xorq	%rax, %rdx
	movq	%rdi, %r8
	cmpq	$97, %rdi
	jb	.LBB3_15
# %bb.14:
	movq	80(%rsi), %rdi
	xorq	88(%rsi), %rdx
	xorq	%rcx, %rdi
	movq	%rdx, %rax
	mulq	%rdi
	xorq	%rax, %rdx
.LBB3_15:
	movq	%r8, %rdi
.LBB3_16:
	movq	-16(%rsi,%rdi), %r8
	xorq	%rdi, %r8
	jmp	.LBB3_17
.LBB3_19:
	movabsq	$4766890152743124950, %rdx      # imm = 0x422765567D8FBFD6
	movq	%rdi, %rax
	movq	%rsi, %rdi
	movq	%rax, %rsi
	jmp	rapidhash_long                  # TAILCALL
.Lfunc_end3:
	.size	hash, .Lfunc_end3-hash
                                        # -- End function
	.p2align	4, 0x90                         # -- Begin function rapidhash_long
	.type	rapidhash_long,@function
rapidhash_long:                         # @rapidhash_long
# %bb.0:
	pushq	%rbp
	pushq	%r15
	pushq	%r14
	pushq	%r13
	pushq	%r12
	pushq	%rbx
	movq	%rdx, %r8
	movabsq	$5418857496715711651, %r12      # imm = 0x4B33A62ED433D4A3
	addq	$-112, %rdi
	movabsq	$-6884282663029611473, %r15     # imm = 0xA0761D6478BD642F
	movabsq	$-1800455987208640293, %r13     # imm = 0xE7037ED1A0B428DB
	movabsq	$-8003715239535429492, %rbp     # imm = 0x90ED1765281C388C
	movq	%rdx, %r10
	movq	%rdx, %r9
	movq	%rdx, %r14
	movq	%rdx, %rcx
	movq	%rdx, %rbx
	movq	%rdx, %r11
	.p2align	4, 0x90
.LBB4_1:                                # =>This Inner Loop Header: Depth=1
	movq	112(%rdi), %rdx
	movabsq	$3257665815644502181, %rax      # imm = 0x2D358DCCAA6C78A5
	xorq	%rax, %rdx
	xorq	120(%rdi), %r8
	movq	%r8, %rax
	mulq	%rdx
	movq	%rdx, %r8
	xorq	%rax, %r8
	movq	128(%rdi), %rdx
	xorq	136(%rdi), %r10
	movabsq	$-8378864009470890807, %rax     # imm = 0x8BB84B93962EACC9
	xorq	%rax, %rdx
	movq	%r10, %rax
	mulq	%rdx
	movq	%rdx, %r10
	xorq	%rax, %r10
	movq	144(%rdi), %rdx
	xorq	%r12, %rdx
	xorq	152(%rdi), %r9
	movq	%r9, %rax
	mulq	%rdx
	movq	%rdx, %r9
	xorq	%rax, %r9
	movq	160(%rdi), %rdx
	xorq	168(%rdi), %r14
	movabsq	$5573817676018592327, %rax      # imm = 0x4D5A2DA51DE1AA47
	xorq	%rax, %rdx
	movq	%r14, %rax
	mulq	%rdx
	movq	%rdx, %r14
	xorq	%rax, %r14
	movq	176(%rdi), %rdx
	xorq	%r15, %rdx
	xorq	184(%rdi), %rcx
	movq	%rcx, %rax
	mulq	%rdx
	movq	%rdx, %rcx
	xorq	%rax, %rcx
	movq	192(%rdi), %rdx
	xorq	200(%rdi), %rbx
	xorq	%r13, %rdx
	movq	%rbx, %rax
	mulq	%rdx
	movq	%rdx, %rbx
	xorq	%rax, %rbx
	movq	208(%rdi), %rdx
	xorq	%rbp, %rdx
	xorq	216(%rdi), %r11
	movq	%r11, %rax
	mulq	%rdx
	movq	%rdx, %r11
	xorq	%rax, %r11
	addq	$112, %rdi
	addq	$-112, %rsi
	cmpq	$112, %rsi
	ja	.LBB4_1
# %bb.2:
	movabsq	$-8378864009470890807, %r15     # imm = 0x8BB84B93962EACC9
	xorq	%r8, %r10
	xorq	%r14, %r9
	xorq	%r10, %r9
	xorq	%rbx, %rcx
	xorq	%r11, %rcx
	xorq	%r9, %rcx
	cmpq	$17, %rsi
	jb	.LBB4_3
# %bb.4:
	movq	112(%rdi), %rdx
	xorq	120(%rdi), %rcx
	xorq	%r12, %rdx
	movq	%rcx, %rax
	mulq	%rdx
	movq	%rdx, %rcx
	xorq	%rax, %rcx
	cmpq	$33, %rsi
	movq	%r15, %r8
	jb	.LBB4_10
# %bb.5:
	movq	128(%rdi), %rdx
	xorq	136(%rdi), %rcx
	xorq	%r12, %rdx
	movq	%rcx, %rax
	mulq	%rdx
	movq	%rdx, %rcx
	xorq	%rax, %rcx
	cmpq	$49, %rsi
	jb	.LBB4_10
# %bb.6:
	movq	144(%rdi), %rdx
	xorq	152(%rdi), %rcx
	xorq	%r8, %rdx
	movq	%rcx, %rax
	mulq	%rdx
	movq	%rdx, %rcx
	xorq	%rax, %rcx
	cmpq	$65, %rsi
	jb	.LBB4_10
# %bb.7:
	movq	160(%rdi), %rdx
	xorq	168(%rdi), %rcx
	xorq	%r8, %rdx
	movq	%rcx, %rax
	mulq	%rdx
	movq	%rdx, %rcx
	xorq	%rax, %rcx
	cmpq	$81, %rsi
	jb	.LBB4_10
# %bb.8:
	xorq	176(%rdi), %r12
	xorq	184(%rdi), %rcx
	movq	%rcx, %rax
	mulq	%r12
	movq	%rdx, %rcx
	xorq	%rax, %rcx
	cmpq	$97, %rsi
	jb	.LBB4_10
# %bb.9:
	movq	192(%rdi), %rdx
	xorq	200(%rdi), %rcx
	xorq	%r8, %rdx
	movq	%rcx, %rax
	mulq	%rdx
	movq	%rdx, %rcx
	xorq	%rax, %rcx
	jmp	.LBB4_10
.LBB4_3:
	movq	%r15, %r8
.LBB4_10:
	movq	96(%rdi,%rsi), %rdx
	xorq	%rsi, %rdx
	xorq	%r8, %rdx
	xorq	104(%rdi,%rsi), %rcx
	movq	%rcx, %rax
	mulq	%rdx
	movabsq	$-6148914691236517206, %rcx     # imm = 0xAAAAAAAAAAAAAAAA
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
.Lfunc_end4:
	.size	rapidhash_long, .Lfunc_end4-rapidhash_long
                                        # -- End function
	.ident	"Ubuntu clang version 18.1.3 (1ubuntu1)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
