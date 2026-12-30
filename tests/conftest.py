"""Functions that are written in chyp and in Python run both in the tests, and the answers are compared."""
import os

os.environ.setdefault('BYSSUS_BACKEND', 'both')         # before byssus is imported, and for the commands that tests start
