# Made by byssus from assembly.
# power with known arguments: 5
	.text
	.globl	power5
	.type	power5, @function
power5:
	movq	%rdi, %rax
	imulq	%rax, %rax
	imulq	%rax, %rax
	imulq	%rdi, %rax
	ret
	.size	power5, .-power5
	.section	.note.GNU-stack,"",@progbits
