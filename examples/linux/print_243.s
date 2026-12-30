# Made by byssus execute.
# Only the system calls that print_power.s does.
	.text
	.globl	_start
_start:
	movl	$1, %eax
	movl	$1, %edi
	leaq	.LC0(%rip), %rsi
	movl	$4, %edx
	syscall
	movl	$60, %eax
	movl	$0, %edi
	syscall
	.section	.rodata
.LC0:
	.byte	50, 52, 51, 10
	.section	.note.GNU-stack,"",@progbits
