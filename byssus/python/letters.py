"""The one thing small Python has that Python has not: a text as the list of its characters, as Chyp keeps it."""


def letters(text):
    out = 0
    for byte in reversed(text.encode('utf-8', 'surrogateescape')):
        out = (byte, out)
    return out


def text(value):
    """The other way: a list of characters as a Python string."""
    out = []
    while type(value) is tuple:
        out.append(value[0])
        value = value[1]
    return bytes(out).decode('utf-8', 'surrogateescape')
