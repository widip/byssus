# Jumps that a definition for each line can't express: the counter is worked out, read and kept like any number.
	.text
	.globl	_start
_start:
	leaq	letter(%rip), %rbx	# 1. a jump to an address in a register
	movl	$97, %ecx
	jmp	*%rbx
	movl	$120, %ecx		# never runs
letter:
	movb	%cl, text(%rip)
	leaq	again(%rip), %rax	# 2. `ret` as a jump: it goes to whatever is on the stack
	pushq	%rax
	ret
	movb	$120, text(%rip)	# never runs
again:
	call	here			# 3. the program reads its own counter
here:
	popq	%rdx
	addq	$there-here, %rdx	# and works out where to go from it
	jmp	*%rdx
	movb	$120, text+1(%rip)	# never runs
there:
	movb	$98, text+1(%rip)
	movl	$1, %r12d		# 4. a table of addresses in memory
	leaq	table(%rip), %r13
	call	*(%r13,%r12,8)
	movl	$1, %eax
	movl	$1, %edi
	leaq	text(%rip), %rsi
	movl	$4, %edx
	syscall
	movl	$60, %eax
	movl	$0, %edi
	syscall
one:
	movb	$49, text+2(%rip)
	ret
two:
	movb	$50, text+2(%rip)
	ret
	.data
table:
	.quad	one, two
text:
	.byte	63, 63, 63, 10
