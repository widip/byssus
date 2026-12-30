	.file	"fifth.c"
	.text
	.globl	fifth
	.type	fifth, @function
fifth:
	pushq	%rbp
	movq	%rsp, %rbp
	movq	%rdi, -24(%rbp)
	movq	-24(%rbp), %rax
	imulq	%rax, %rax
	movq	%rax, -8(%rbp)
	movq	-8(%rbp), %rax
	imulq	%rax, %rax
	imulq	-24(%rbp), %rax
	popq	%rbp
	ret
	.size	fifth, .-fifth
	.ident	"GCC: (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0"
	.section	.note.GNU-stack,"",@progbits
