# Made by byssus from assembly.
# fifth with known arguments: nothing
	.text
	.globl	fifth_fast
	.type	fifth_fast, @function
fifth_fast:
	movq	%rdi, %rax
	imulq	%rdi, %rax
	imulq	%rax, %rax
	imulq	%rdi, %rax
	ret
	.size	fifth_fast, .-fifth_fast
	.section	.note.GNU-stack,"",@progbits
