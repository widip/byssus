	.text
	.file	"s16.c"
	.globl	hash                            # -- Begin function hash
	.p2align	4, 0x90
	.type	hash,@function
hash:                                   # @hash
# %bb.0:
	movabsq	$4766890152743124950, %rcx      # imm = 0x422765567D8FBFD6
	cmpq	$4, %rdi
	jb	.LBB0_4
# %bb.1:
	xorq	%rdi, %rcx
	cmpq	$8, %rdi
	jb	.LBB0_3
# %bb.2:
	movq	(%rsi), %rdx
	movq	-8(%rsi,%rdi), %rax
	jmp	.LBB0_7
.LBB0_4:
	testq	%rdi, %rdi
	je	.LBB0_5
# %bb.6:
	movzbl	(%rsi), %eax
	shlq	$45, %rax
	movzbl	-1(%rsi,%rdi), %edx
	orq	%rax, %rdx
	movq	%rdi, %rax
	shrq	%rax
	movzbl	(%rsi,%rax), %eax
	jmp	.LBB0_7
.LBB0_3:
	movl	(%rsi), %edx
	movl	-4(%rsi,%rdi), %eax
	jmp	.LBB0_7
.LBB0_5:
	xorl	%edx, %edx
	xorl	%eax, %eax
.LBB0_7:
	xorq	%rcx, %rax
	movabsq	$-8378864009470890807, %rcx     # imm = 0x8BB84B93962EACC9
	xorq	%rcx, %rdx
	mulq	%rdx
	movabsq	$-6148914691236517206, %rsi     # imm = 0xAAAAAAAAAAAAAAAA
	xorq	%rax, %rsi
	xorq	%rcx, %rdi
	xorq	%rdx, %rdi
	movq	%rdi, %rax
	mulq	%rsi
	xorq	%rdx, %rax
	retq
.Lfunc_end0:
	.size	hash, .Lfunc_end0-hash
                                        # -- End function
	.ident	"Ubuntu clang version 18.1.3 (1ubuntu1)"
	.section	".note.GNU-stack","",@progbits
