# Made by byssus from assembly.
# power with known arguments: nothing
	.text
	.globl	fast
	.type	fast, @function
fast:
	testq	%rdi, %rdi
	je	.L2
	movq	$1, %rax
.L3:
	testq	$1, %rdi
	je	.L4
	imulq	%rsi, %rax
	movq	%rdi, %rcx
	shrq	$63, %rcx
	imulq	%rsi, %rsi
	addq	%rcx, %rdi
	sarq	$1, %rdi
	jne	.L3
	ret
.L4:
	imulq	%rsi, %rsi
	movq	%rdi, %rcx
	shrq	$63, %rcx
	addq	%rcx, %rdi
	sarq	$1, %rdi
	jne	.L3
	ret
.L2:
	movq	$1, %rax
	ret
	.size	fast, .-fast
	.section	.note.GNU-stack,"",@progbits
