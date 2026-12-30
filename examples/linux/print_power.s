	.file	"print_power.c"
	.text
	.type	syscall3, @function
syscall3:
	movq	%rdi, %rax
	movq	%rsi, %rdi
	movq	%rdx, %rsi
	movq	%rcx, %rdx
#APP
# 4 "print_power.c" 1
	syscall
# 0 "" 2
#NO_APP
	ret
	.size	syscall3, .-syscall3
	.type	power, @function
power:
	testq	%rdi, %rdi
	je	.L6
	movl	$1, %eax
	jmp	.L5
.L4:
	imulq	%rsi, %rsi
	sarq	%rdi
	je	.L8
.L5:
	testb	$1, %dil
	je	.L4
	imulq	%rsi, %rax
	jmp	.L4
.L8:
	ret
.L6:
	movl	$1, %eax
	ret
	.size	power, .-power
	.type	print, @function
print:
	subq	$40, %rsp
	movb	$10, 23(%rsp)
	movl	$22, %ecx
	movabsq	$7378697629483820647, %rsi
.L10:
	movq	%rdi, %rax
	imulq	%rsi
	sarq	$2, %rdx
	movq	%rdi, %rax
	sarq	$63, %rax
	subq	%rax, %rdx
	leaq	(%rdx,%rdx,4), %rax
	addq	%rax, %rax
	subq	%rax, %rdi
	addl	$48, %edi
	movb	%dil, (%rsp,%rcx)
	movq	%rdx, %rdi
	movq	%rcx, %rax
	subq	$1, %rcx
	testq	%rdx, %rdx
	jne	.L10
	movl	$24, %ecx
	subl	%eax, %ecx
	movslq	%ecx, %rcx
	cltq
	leaq	(%rsp,%rax), %rdx
	movl	$1, %esi
	movl	$1, %edi
	call	syscall3
	addq	$40, %rsp
	ret
	.size	print, .-print
	.globl	_start
	.type	_start, @function
_start:
	subq	$8, %rsp
	movl	$3, %esi
	movl	$5, %edi
	call	power
	movq	%rax, %rdi
	call	print
	movl	$0, %ecx
	movl	$0, %edx
	movl	$0, %esi
	movl	$60, %edi
	call	syscall3
	addq	$8, %rsp
	ret
	.size	_start, .-_start
	.ident	"GCC: (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0"
	.section	.note.GNU-stack,"",@progbits
