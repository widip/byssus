# A jump to an address in a register. The line in between never runs.
	.text
	.globl	_start
_start:
	leaq	there(%rip), %rbx
	jmp	*%rbx
	movl	$1, %edi
there:
	movl	$60, %eax
	syscall
